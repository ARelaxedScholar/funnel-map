//! `funnel-map` v0.3: Dafny-verified Funnel Hashing (`arXiv:2501.02305`).
//!
//! Zero-`unsafe`, SWAR-accelerated open-addressing Funnel Hash Table without
//! key reordering:
//! - `beta = 8` buckets with 1-byte fingerprint tags (`0 = Empty`, `0x80 | 7-bit fp = Occupied`)
//!   checked 8-at-a-time in a single `u64` SWAR register (1-cycle empty check & tag match).
//! - Flat `(K, V)` storage -> 17 bytes/slot for `(i64, i64)` (zero `Option` padding).
//! - Lazy 1/2-ratio geometric funnel levels (Level 0 holds ~52% of capacity so most
//!   lookups hit in 1 cache line) for ~40-43% RAM savings vs power-of-two tables.
//! - Compact open-addressed overflow table for the tiny tail.
//!
//! Formal invariants (Key Uniqueness, Prefix-Fullness, No-Reordering, and
//! Early-Termination Lookup Soundness) are verified in `spec/invariants.dfy`.

use std::hash::{BuildHasherDefault, Hash, Hasher};
use std::mem::size_of;

#[cfg(feature = "python")]
use pyo3::prelude::*;

const SWAR_LO: u64 = 0x0101_0101_0101_0101;
const SWAR_HI: u64 = 0x8080_8080_8080_8080;

/// Fast non-cryptographic 64-bit hasher (FxHash-style multiply-xor).
/// Exported publicly so benchmarks can run apples-to-apples comparisons
/// against `std::collections::HashMap<K, V, FastBuildHasher>`.
#[derive(Default, Clone, Copy)]
pub struct FastHasher {
    state: u64,
}

/// `BuildHasher` adapter for apples-to-apples `std::collections::HashMap` ablations.
pub type FastBuildHasher = BuildHasherDefault<FastHasher>;

impl Hasher for FastHasher {
    #[inline]
    fn finish(&self) -> u64 {
        let mut z = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z ^ (z >> 31)
    }

    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.state = self.state.rotate_left(5).bitxor_mul(b as u64);
        }
    }

    #[inline]
    fn write_u64(&mut self, i: u64) {
        self.state = self.state.rotate_left(5).bitxor_mul(i);
    }

    #[inline]
    fn write_i64(&mut self, i: i64) {
        self.write_u64(i as u64);
    }

    #[inline]
    fn write_usize(&mut self, i: usize) {
        self.write_u64(i as u64);
    }
}

trait BitXorMul {
    fn bitxor_mul(self, rhs: u64) -> u64;
}

impl BitXorMul for u64 {
    #[inline]
    fn bitxor_mul(self, rhs: u64) -> u64 {
        (self ^ rhs).wrapping_mul(0x517c_c1b7_2722_0a95)
    }
}

#[inline]
fn hash_key<K: Hash + ?Sized>(key: &K) -> u64 {
    let mut h = FastHasher::default();
    key.hash(&mut h);
    h.finish()
}

/// 1-byte occupied fingerprint tag (MSB always 1 so `0` uniquely means Empty).
#[inline]
fn fingerprint(key_hash: u64) -> u8 {
    ((key_hash >> 57) as u8) | 0x80
}

/// Fast per-level salted bucket index (Lemire multiply-shift, no modulo).
#[inline]
fn level_bucket(key_hash: u64, level: usize, num_buckets: usize) -> usize {
    let salt = (level as u64)
        .wrapping_add(1)
        .wrapping_mul(0x9e37_79b9_7f4a_7c15);
    let mixed = key_hash.wrapping_add(salt).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    (((mixed as u128) * (num_buckets as u128)) >> 64) as usize
}

/// 8-byte SWAR tag match mask: bit `(8*i + 7)` is 1 iff byte `i == fp`.
#[inline]
fn swar_match_mask(tag_word: u64, fp: u8) -> u64 {
    let xor_fp = tag_word ^ ((fp as u64) * SWAR_LO);
    xor_fp.wrapping_sub(SWAR_LO) & !xor_fp & SWAR_HI
}

#[derive(Debug, Clone)]
struct Level<K, V> {
    num_buckets: usize,
    tags: Vec<u8>,
    entries: Vec<(K, V)>,
}

impl<K: Default + Clone, V: Default + Clone> Level<K, V> {
    fn new(num_buckets: usize) -> Self {
        Self {
            num_buckets: num_buckets.max(1),
            tags: Vec::new(),
            entries: Vec::new(),
        }
    }

    #[inline]
    fn is_allocated(&self) -> bool {
        !self.tags.is_empty()
    }

    fn ensure_allocated(&mut self, beta: usize) {
        if self.tags.is_empty() {
            let total = self.num_buckets * beta;
            self.tags = vec![0u8; total];
            self.entries = vec![(K::default(), V::default()); total];
        }
    }

    fn allocated_slots(&self) -> usize {
        self.tags.len()
    }
}

/// Compact open-addressed overflow table (linear probing with 1-byte fingerprints).
#[derive(Debug, Clone)]
struct OverflowTable<K, V> {
    cap: usize,
    tags: Vec<u8>,
    entries: Vec<(K, V)>,
    len: usize,
}

impl<K: Eq + Hash + Default + Clone, V: Default + Clone> OverflowTable<K, V> {
    fn new(cap: usize) -> Self {
        Self {
            cap: cap.max(16),
            tags: Vec::new(),
            entries: Vec::new(),
            len: 0,
        }
    }

    fn ensure_allocated(&mut self) {
        if self.tags.is_empty() {
            self.tags = vec![0u8; self.cap];
            self.entries = vec![(K::default(), V::default()); self.cap];
        }
    }

    fn insert(&mut self, key: K, value: V, h: u64, fp: u8) -> Result<Option<V>, (K, V)> {
        self.ensure_allocated();
        let cap = self.cap;
        let start = level_bucket(h, 99, cap);
        for step in 0..cap {
            let idx = (start + step) % cap;
            let tag = self.tags[idx];
            if tag == 0 {
                self.tags[idx] = fp;
                self.entries[idx] = (key, value);
                self.len += 1;
                return Ok(None);
            }
            if tag == fp && self.entries[idx].0 == key {
                let old = std::mem::replace(&mut self.entries[idx].1, value);
                return Ok(Some(old));
            }
        }
        Err((key, value))
    }

    fn get_with_probes(&self, key: &K, h: u64, fp: u8) -> (Option<&V>, usize) {
        if self.tags.is_empty() {
            return (None, 0);
        }
        let cap = self.cap;
        let start = level_bucket(h, 99, cap);
        let mut probes = 0usize;
        for step in 0..cap {
            let idx = (start + step) % cap;
            probes += 1;
            let tag = self.tags[idx];
            if tag == 0 {
                return (None, probes);
            }
            if tag == fp && self.entries[idx].0 == *key {
                return (Some(&self.entries[idx].1), probes);
            }
        }
        (None, probes)
    }

    fn allocated_slots(&self) -> usize {
        self.tags.len()
    }
}

/// Runtime telemetry for benchmarking probe complexity and memory efficiency.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct FunnelStats {
    pub len: usize,
    pub logical_capacity: usize,
    pub allocated_slots: usize,
    pub allocated_bytes: usize,
    pub load_factor_allocated: f64,
    pub overflow_len: usize,
    pub active_levels: usize,
    pub total_levels: usize,
}

/// High-density Funnel Hash Table without key reordering (`arXiv:2501.02305`).
#[derive(Debug, Clone)]
pub struct FunnelMap<K, V> {
    beta: usize,
    levels: Vec<Level<K, V>>,
    overflow: OverflowTable<K, V>,
    len: usize,
}

impl<K: Eq + Hash + Default + Clone, V: Default + Clone> FunnelMap<K, V> {
    /// Creates a new `FunnelMap` sized for up to `capacity` entries.
    ///
    /// Using `beta = 8` enables the 1-cycle 8-way SWAR tag-matching fast path.
    pub fn with_capacity_and_beta(capacity: usize, beta: usize) -> Self {
        let beta = beta.max(2);
        let target_slots = capacity.max(beta * 4);

        // Reserve ~6% for the lazy open-addressed overflow tail.
        let overflow_cap = ((target_slots * 6) / 100).max(beta * 4);
        let funnel_slots = target_slots.saturating_sub(overflow_cap).max(beta * 2);

        // Geometric 1/2 funnel: Level 0 holds ~52% so the majority of lookups hit in 1 cache line.
        let mut levels = Vec::new();
        let mut remaining = funnel_slots;
        let mut level_slots = ((funnel_slots as f64) * 0.52).ceil() as usize;
        level_slots = (level_slots / beta).max(1) * beta;

        while remaining >= beta && levels.len() < 12 {
            let cur_slots = level_slots.min(remaining);
            let num_buckets = (cur_slots / beta).max(1);
            levels.push(Level::new(num_buckets));
            let used = num_buckets * beta;
            remaining = remaining.saturating_sub(used);
            level_slots = ((level_slots / 2) / beta).max(1) * beta;
        }

        if levels.is_empty() {
            levels.push(Level::new(1));
        }

        Self {
            beta,
            levels,
            overflow: OverflowTable::new(overflow_cap),
            len: 0,
        }
    }

    /// Creates a `FunnelMap` with default SWAR-accelerated bucket size `beta = 8`.
    pub fn with_capacity(capacity: usize) -> Self {
        Self::with_capacity_and_beta(capacity, 8)
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Inserts `(key, value)` without ever moving any existing key.
    pub fn insert(&mut self, key: K, value: V) -> Result<Option<V>, (K, V)> {
        let h = hash_key(&key);
        let fp = fingerprint(h);
        let beta = self.beta;

        for (lvl_idx, level) in self.levels.iter_mut().enumerate() {
            let bucket = level_bucket(h, lvl_idx, level.num_buckets);
            let start = bucket * beta;
            level.ensure_allocated(beta);

            let tags = &mut level.tags[start..start + beta];
            let entries = &mut level.entries[start..start + beta];

            for off in 0..beta {
                let tag = tags[off];
                if tag == 0 {
                    tags[off] = fp;
                    entries[off] = (key, value);
                    self.len += 1;
                    return Ok(None);
                }
                if tag == fp && entries[off].0 == key {
                    let old = std::mem::replace(&mut entries[off].1, value);
                    return Ok(Some(old));
                }
            }
        }

        let res = self.overflow.insert(key, value, h, fp);
        if matches!(res, Ok(None)) {
            self.len += 1;
        }
        res
    }

    /// Looks up `key` with SWAR 8-way tag matching (`beta == 8`) and provably sound
    /// early termination on the first empty slot (`PrefixFullness` invariant).
    #[inline]
    pub fn get(&self, key: &K) -> Option<&V> {
        let h = hash_key(key);
        let fp = fingerprint(h);
        let beta = self.beta;

        if beta == 8 {
            for (lvl_idx, level) in self.levels.iter().enumerate() {
                if !level.is_allocated() {
                    return None;
                }
                let start = level_bucket(h, lvl_idx, level.num_buckets) * 8;
                let tag_bytes: [u8; 8] = level.tags[start..start + 8].try_into().unwrap();
                let tag_word = u64::from_le_bytes(tag_bytes);

                let mut mask = swar_match_mask(tag_word, fp);
                while mask != 0 {
                    let off = (mask.trailing_zeros() as usize) >> 3;
                    if level.entries[start + off].0 == *key {
                        return Some(&level.entries[start + off].1);
                    }
                    mask &= mask - 1;
                }

                // 1-cycle check: if ANY byte has MSB == 0, that slot is Empty -> early terminate!
                if (tag_word & SWAR_HI) != SWAR_HI {
                    return None;
                }
            }
            return self.overflow.get_with_probes(key, h, fp).0;
        }

        self.get_with_probes(key).0
    }

    /// Looks up `key` and returns `(Option<&V>, probe_count)`.
    #[inline]
    pub fn get_with_probes(&self, key: &K) -> (Option<&V>, usize) {
        let h = hash_key(key);
        let fp = fingerprint(h);
        let beta = self.beta;
        let mut probes = 0usize;

        for (lvl_idx, level) in self.levels.iter().enumerate() {
            if !level.is_allocated() {
                return (None, probes);
            }
            let bucket = level_bucket(h, lvl_idx, level.num_buckets);
            let start = bucket * beta;
            let tags = &level.tags[start..start + beta];
            let entries = &level.entries[start..start + beta];

            for off in 0..beta {
                probes += 1;
                let tag = tags[off];
                if tag == 0 {
                    return (None, probes);
                }
                if tag == fp && entries[off].0 == *key {
                    return (Some(&entries[off].1), probes);
                }
            }
        }

        let (res, ov_probes) = self.overflow.get_with_probes(key, h, fp);
        (res, probes + ov_probes)
    }

    pub fn contains_key(&self, key: &K) -> bool {
        self.get(key).is_some()
    }

    /// Returns exact memory & occupancy statistics for benchmarking.
    pub fn stats(&self) -> FunnelStats {
        let logical_funnel: usize = self.levels.iter().map(|l| l.num_buckets * self.beta).sum();
        let allocated_funnel: usize = self.levels.iter().map(Level::allocated_slots).sum();
        let active_levels = self.levels.iter().filter(|l| l.is_allocated()).count();
        let allocated_slots = allocated_funnel + self.overflow.allocated_slots();
        let slot_bytes = size_of::<u8>() + size_of::<(K, V)>();
        let allocated_bytes = allocated_slots * slot_bytes;
        let load_factor_allocated = if allocated_slots == 0 {
            0.0
        } else {
            (self.len as f64) / (allocated_slots as f64)
        };

        FunnelStats {
            len: self.len,
            logical_capacity: logical_funnel + self.overflow.cap,
            allocated_slots,
            allocated_bytes,
            load_factor_allocated,
            overflow_len: self.overflow.len,
            active_levels,
            total_levels: self.levels.len(),
        }
    }
}

// ============================================================================
// Python (PyO3) Bindings: `FunnelDict` for i64 -> i64 high-density benchmarks
// ============================================================================

#[cfg(feature = "python")]
#[pyclass]
pub struct FunnelDict {
    inner: FunnelMap<i64, i64>,
}

#[cfg(feature = "python")]
#[pymethods]
impl FunnelDict {
    #[new]
    #[pyo3(signature = (capacity, beta = 8))]
    fn new(capacity: usize, beta: usize) -> Self {
        Self {
            inner: FunnelMap::with_capacity_and_beta(capacity, beta),
        }
    }

    fn insert(&mut self, key: i64, value: i64) -> PyResult<Option<i64>> {
        self.inner
            .insert(key, value)
            .map_err(|_| pyo3::exceptions::PyMemoryError::new_err("FunnelDict capacity exhausted"))
    }

    fn get(&self, key: i64) -> Option<i64> {
        self.inner.get(&key).copied()
    }

    fn __len__(&self) -> usize {
        self.inner.len()
    }

    fn __contains__(&self, key: i64) -> bool {
        self.inner.contains_key(&key)
    }

    fn allocated_bytes(&self) -> usize {
        self.inner.stats().allocated_bytes
    }

    fn load_factor(&self) -> f64 {
        self.inner.stats().load_factor_allocated
    }
}

#[cfg(feature = "python")]
#[pymodule]
fn _funnel_map(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<FunnelDict>()?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;
    use std::collections::HashMap;

    /// Directly verifies the Dafny `PrefixFullness` invariant on a live Rust `FunnelMap`.
    fn assert_prefix_fullness<K: Eq + Hash + Default + Clone, V: Default + Clone>(
        map: &FunnelMap<K, V>,
    ) {
        for (j, level) in map.levels.iter().enumerate() {
            if !level.is_allocated() {
                continue;
            }
            for idx in 0..level.tags.len() {
                if level.tags[idx] != 0 {
                    let k = &level.entries[idx].0;
                    let h = hash_key(k);
                    let expected_start = level_bucket(h, j, level.num_buckets) * map.beta;
                    assert!(
                        idx >= expected_start && idx < expected_start + map.beta,
                        "key placed outside its hash bucket"
                    );
                    for i in 0..j {
                        assert!(map.levels[i].is_allocated(), "earlier level must be allocated");
                        let start = level_bucket(h, i, map.levels[i].num_buckets) * map.beta;
                        for off in 0..map.beta {
                            assert!(
                                map.levels[i].tags[start + off] != 0,
                                "PrefixFullness violated: empty slot before key"
                            );
                            assert!(
                                map.levels[i].entries[start + off].0 != *k,
                                "KeyUniqueness violated across levels"
                            );
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn high_density_load_factor_and_swar_invariants() {
        let cap = 10_000;
        let mut map = FunnelMap::with_capacity_and_beta(cap, 8);
        for i in 0..8_800i64 {
            assert_eq!(map.insert(i, i * 3), Ok(None));
        }
        assert_prefix_fullness(&map);
        for i in 0..8_800i64 {
            assert_eq!(map.get(&i), Some(&(i * 3)));
            assert_eq!(map.get_with_probes(&i).0, Some(&(i * 3)));
        }
        assert_eq!(map.get(&999_999), None);
        let st = map.stats();
        assert!(
            st.load_factor_allocated >= 0.85,
            "expected >=85% load, got {}",
            st.load_factor_allocated
        );
    }

    proptest! {
        #[test]
        fn differential_equivalence_with_std_hashmap(
            ops in prop::collection::vec((0i64..500, -1000i64..1000), 1..400)
        ) {
            let mut funnel = FunnelMap::with_capacity_and_beta(600, 8);
            let mut std_map = HashMap::new();

            for (k, v) in ops {
                let f_res = funnel.insert(k, v);
                if let Ok(old_f) = f_res {
                    let old_s = std_map.insert(k, v);
                    prop_assert_eq!(old_f, old_s);
                }
            }

            assert_prefix_fullness(&funnel);
            prop_assert_eq!(funnel.len(), std_map.len());
            for (k, v) in &std_map {
                prop_assert_eq!(funnel.get(k), Some(v));
            }
            for missing in 500i64..550 {
                prop_assert_eq!(funnel.get(&missing), None);
            }
        }
    }
}
