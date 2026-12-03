# funnel-map

> **Dafny-verified Funnel Hashing** (`arXiv:2501.02305`) — a high-density, no-reordering open-addressing hash map in Rust with Python (`PyO3`) bindings.

## What This Implements
Implements **Funnel Hashing** from *Optimal Bounds for Open Addressing Without Reordering* (Farach-Colton, Krapivin, & Kuszmaul, 2025, [`arXiv:2501.02305`](https://arxiv.org/abs/2501.02305)):
- **Zero key reordering:** Once inserted, keys never move.
- **Lazy geometric funnel levels:** Allocates shrinking 3/4-ratio sub-tables on demand instead of doubling a single backing array by 2×, targeting **85–95% memory density** with no stop-the-world resize spikes.
- **Formally verified invariants:** Core invariants are proved in **Dafny 4** ([`spec/invariants.dfy`](spec/invariants.dfy)) with **zero `assume`** and **zero `{:axiom}`**.

## Verified Apples-to-Apples Ablation Study (Zero `unsafe`)

Full reproducible 3-table study in [`BENCHMARK_STUDY.md`](BENCHMARK_STUDY.md) (`cargo run --release --example profile_study`), comparing `FunnelMap` against `std::collections::HashMap` using the **exact same `FastHasher`** (removing SipHash bias) as well as Rust's default SipHash:

| Variant (`N = 270,000`, 90% load) | Backing RAM | Hit | Miss | Insert Avg | Max Insert Spike |
|---|---:|---:|---:|---:|---:|
| `FunnelMap` (`beta=4`, scalar tags, FastHash) | **4.86 MB** (−42.8%) | 22.3 ns | 33.3 ns | 48.0 ns | 57.1 µs |
| **`FunnelMap` (`beta=8`, SWAR 8-way, FastHash)** | **4.86 MB** (−42.8%) | **14.7 ns** | 25.1 ns | 49.3 ns | **56.4 µs** |
| `std::HashMap` (dynamic resize, **FastHash**) | 8.50 MB | 9.0 ns | **2.9 ns** | 46.6 ns | 1,087.5 µs |
| `std::HashMap` (`with_capacity`, **FastHash**) | 8.50 MB | **5.2 ns** | **2.7 ns** | **39.9 ns** | **26.9 µs** |
| `std::HashMap` (dynamic resize, default SipHash) | 8.50 MB | 27.5 ns | 8.0 ns | 56.0 ns | 1,564.3 µs |

### Honest Takeaways (Where It Wins & Where It Doesn't)
- **Wins:** Cuts backing RAM by **−15.2% to −47.0%** across every scale (`10K → 1M`), matches/beats dynamic `Std(FastHash)` on bulk insert at ≥270K (`62.1 vs 72.6 ns` at 1M), and cuts stop-the-world resize spikes by **20–74×** (`167 µs` vs `12.3 ms` at 1M) with **0 `unsafe`**.
- **Tradeoffs:** On the exact same hasher, SIMD `hashbrown` is still **~1.3–2.2× faster on hits** and **5–8× faster on 100% negative lookups (misses)**, because a miss in a 90%-full Funnel table walks through full early buckets before reaching an empty slot.
- **Recommended sweet spot:** **85–90% target load** (`−39% to −43% RAM`, `13–14 ns` hits).

## Standing on the Shoulders of Giants (Prior Art & Attribution)
See [`CITATION.cff`](CITATION.cff) for machine-readable citations:
- **Farach-Colton, M., Krapivin, A., & Kuszmaul, W. (2025)** — *Optimal Bounds for Open Addressing Without Reordering* (`arXiv:2501.02305`)
- **Yao, A. C.-C. (1985)** — *Uniform Hashing is Optimal* (JACM)
- **Knuth, D. E. (1998)** — *The Art of Computer Programming, Vol. 3*
- **Pagh, R., & Rodler, F. F. (2004)** — *Cuckoo Hashing* (Journal of Algorithms)

## Explicit Trust Boundary (Radical Transparency)
- **Formally proved in Dafny 4 (`spec/invariants.dfy`, Z3 SMT):**
  1. `KeyUniqueness` across all geometric levels and the overflow array.
  2. `PrefixFullness` (if key `k` is in level `j`, every earlier bucket `BucketIdx(i, k)` for `i < j` is completely occupied without `k`).
  3. `NoReorderingExceptKey` (insert never moves or empties any existing key).
  4. `Lookup` soundness & completeness with early termination on the first `Empty` slot.
- **Verified via Rust `proptest` & differential testing (`src/lib.rs`):**
  1. Exact equivalence with `std::collections::HashMap` under randomized insert/overwrite/lookup sequences.
  2. Live runtime verification of `PrefixFullness` and `KeyUniqueness`.
  3. Concrete SplitMix64 + Lemire multiply-shift hashing (Dafny verifies the structural invariants independently of the hash function's cryptographic quality; probabilistic $O(\log^2 \varepsilon^{-1})$ probe-complexity bounds are proved in `arXiv:2501.02305` under uniform hashing).

See [`AUDIT_DOSSIER.md`](AUDIT_DOSSIER.md) for the full adversarial alignment checklist.

## Quickstart

### 1. Formal Verification (Dafny 4)
```bash
dafny verify spec/invariants.dfy
```

### 2. Rust Tests & Criterion Benchmarks
```bash
cargo clippy --all-targets -- -D warnings
cargo test --release
cargo bench
```

### 3. Python (`PyO3` / `maturin`) & 900K-Key Benchmark
```bash
pip install maturin pytest
maturin develop --release
pytest -q
python3 benches/bench_python.py
```

## License
MIT
