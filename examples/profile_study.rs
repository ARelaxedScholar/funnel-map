//! DeepSeek-Style Ablation & Performance Profile Study for `funnel-map` v0.3.
//!
//! Apples-to-apples comparisons isolating:
//!   Table 1: Scale Profile (10K -> 1M) — FunnelMap(FastHash) vs Std(FastHash) vs Std(SipHash)
//!   Table 2: Load-Factor Pareto Curve (75%, 85%, 90%, 95% at N = 270K)
//!   Table 3: Architectural Ablation (beta=4 scalar vs beta=8 SWAR; dynamic vs preallocated Std)
//!
//! Run with:
//!   cargo run --release --example profile_study

use funnel_map::{FastBuildHasher, FunnelMap};
use std::collections::HashMap;
use std::fs;
use std::hash::BuildHasher;
use std::mem::size_of;
use std::time::Instant;

fn std_backing_bytes<S>(map: &HashMap<i64, i64, S>) -> usize {
    let buckets = ((map.capacity() * 8) / 7).max(8).next_power_of_two();
    buckets * (size_of::<(i64, i64)>() + 1)
}

struct StdBench {
    mb: f64,
    ins_ns: f64,
    max_ins_us: f64,
    hit_ns: f64,
    miss_ns: f64,
}

fn bench_std<S: BuildHasher + Default>(
    n: usize,
    hit_keys: &[i64],
    miss_keys: &[i64],
    prealloc: bool,
) -> StdBench {
    let mut map: HashMap<i64, i64, S> = if prealloc {
        HashMap::with_capacity_and_hasher(n, S::default())
    } else {
        HashMap::with_hasher(S::default())
    };

    let mut max_ins_ns: u128 = 0;
    let t0 = Instant::now();
    for i in 0..n as i64 {
        let ti = Instant::now();
        map.insert(i, i.wrapping_mul(7));
        let dt = ti.elapsed().as_nanos();
        if dt > max_ins_ns {
            max_ins_ns = dt;
        }
    }
    let ins_ns = (t0.elapsed().as_nanos() as f64) / (n as f64);

    let mut sink: i64 = 0;
    let t0 = Instant::now();
    for k in hit_keys {
        if let Some(&v) = map.get(k) {
            sink = sink.wrapping_add(v);
        }
    }
    let hit_ns = (t0.elapsed().as_nanos() as f64) / (hit_keys.len() as f64);

    let t0 = Instant::now();
    for k in miss_keys {
        if let Some(&v) = map.get(k) {
            sink = sink.wrapping_add(v);
        }
    }
    let miss_ns = (t0.elapsed().as_nanos() as f64) / (miss_keys.len() as f64);
    std::hint::black_box(sink);

    StdBench {
        mb: (std_backing_bytes(&map) as f64) / 1_048_576.0,
        ins_ns,
        max_ins_us: (max_ins_ns as f64) / 1_000.0,
        hit_ns,
        miss_ns,
    }
}

struct FunnelBench {
    mb: f64,
    actual_load_pct: f64,
    overflow_len: usize,
    ins_ns: f64,
    max_ins_us: f64,
    hit_ns: f64,
    miss_ns: f64,
    avg_probes: f64,
    p99_probes: usize,
}

fn bench_funnel(
    n: usize,
    target_load: f64,
    beta: usize,
    hit_keys: &[i64],
    miss_keys: &[i64],
) -> FunnelBench {
    let cap = ((n as f64) / target_load).ceil() as usize;
    let mut map = FunnelMap::with_capacity_and_beta(cap, beta);

    let mut max_ins_ns: u128 = 0;
    let t0 = Instant::now();
    for i in 0..n as i64 {
        let ti = Instant::now();
        let _ = map.insert(i, i.wrapping_mul(7));
        let dt = ti.elapsed().as_nanos();
        if dt > max_ins_ns {
            max_ins_ns = dt;
        }
    }
    let ins_ns = (t0.elapsed().as_nanos() as f64) / (n as f64);

    let mut sink: i64 = 0;
    let t0 = Instant::now();
    for k in hit_keys {
        if let Some(&v) = map.get(k) {
            sink = sink.wrapping_add(v);
        }
    }
    let hit_ns = (t0.elapsed().as_nanos() as f64) / (hit_keys.len() as f64);

    let t0 = Instant::now();
    for k in miss_keys {
        if let Some(&v) = map.get(k) {
            sink = sink.wrapping_add(v);
        }
    }
    let miss_ns = (t0.elapsed().as_nanos() as f64) / (miss_keys.len() as f64);
    std::hint::black_box(sink);

    let sample_n = hit_keys.len().min(50_000);
    let mut probes: Vec<usize> = hit_keys[..sample_n]
        .iter()
        .map(|k| map.get_with_probes(k).1)
        .collect();
    probes.sort_unstable();
    let avg_probes = (probes.iter().sum::<usize>() as f64) / (sample_n as f64);
    let p99_probes = probes[(sample_n * 99) / 100];

    let st = map.stats();
    FunnelBench {
        mb: (st.allocated_bytes as f64) / 1_048_576.0,
        actual_load_pct: st.load_factor_allocated * 100.0,
        overflow_len: st.overflow_len,
        ins_ns,
        max_ins_us: (max_ins_ns as f64) / 1_000.0,
        hit_ns,
        miss_ns,
        avg_probes,
        p99_probes,
    }
}

fn make_queries(n: usize) -> (Vec<i64>, Vec<i64>) {
    let q = n.min(200_000);
    let hits = (0..q)
        .map(|i| (((i as u64).wrapping_mul(2_654_435_761)) % (n as u64)) as i64)
        .collect();
    let misses = (0..q).map(|i| (n as i64) + 1_000_000 + (i as i64)).collect();
    (hits, misses)
}

fn main() {
    let mut md = String::new();
    md.push_str("# `funnel-map` v0.3 — Apples-to-Apples Ablation & Performance Study\n\n");
    md.push_str(
        "Compares **`FunnelMap` (FastHash, 0 `unsafe`)** against both **`Std(FastHash)`** (exact same hash function, apples-to-apples) and **`Std(SipHash)`** (Rust default).\n\n",
    );

    // Table 1: Scale Profile (Apples-to-Apples)
    md.push_str("## 1. Scale Profile (90% Target Load — Same Hasher vs Default Hasher)\n\n");
    md.push_str("| N Keys | RAM: Funnel vs Std (Delta) | Hit: Funnel / Std(Fast) / Std(Sip) | Miss: Funnel / Std(Fast) / Std(Sip) | Insert: Funnel / Std(Fast) / Std(Sip) | Max Spike: Funnel / Std(Fast) |\n");
    md.push_str("|---:|---:|---:|---:|---:|---:|\n");

    for n in [10_000usize, 100_000, 200_000, 270_000, 1_000_000] {
        let (hits, misses) = make_queries(n);
        let f = bench_funnel(n, 0.90, 8, &hits, &misses);
        let sf = bench_std::<FastBuildHasher>(n, &hits, &misses, false);
        let ss = bench_std::<std::collections::hash_map::RandomState>(n, &hits, &misses, false);
        let ram_delta = ((f.mb - sf.mb) / sf.mb) * 100.0;

        md.push_str(&format!(
            "| {} | {:.2} vs {:.2} MB ({:+.1}%) | {:.1} / {:.1} / {:.1} ns | {:.1} / {:.1} / {:.1} ns | {:.1} / {:.1} / {:.1} ns | {:.1} / {:.1} µs |\n",
            n, f.mb, sf.mb, ram_delta,
            f.hit_ns, sf.hit_ns, ss.hit_ns,
            f.miss_ns, sf.miss_ns, ss.miss_ns,
            f.ins_ns, sf.ins_ns, ss.ins_ns,
            f.max_ins_us, sf.max_ins_us,
        ));
    }

    // Table 2: Load-Factor Pareto Curve at 270K
    md.push_str("\n## 2. Load-Factor Pareto Curve (N = 270,000, Same Hasher)\n\n");
    md.push_str("| Target Load | Funnel RAM | RAM vs Std | Hit: Funnel / Std(Fast) | Miss: Funnel / Std(Fast) | Probes (Avg / p99) | Overflow |\n");
    md.push_str("|---:|---:|---:|---:|---:|---:|---:|\n");

    let (hits_270, misses_270) = make_queries(270_000);
    let sf_270 = bench_std::<FastBuildHasher>(270_000, &hits_270, &misses_270, false);
    for load in [0.75, 0.85, 0.90, 0.95] {
        let f = bench_funnel(270_000, load, 8, &hits_270, &misses_270);
        let ram_delta = ((f.mb - sf_270.mb) / sf_270.mb) * 100.0;
        md.push_str(&format!(
            "| {:.0}% | {:.2} MB ({:.0}%) | {:+.1}% | {:.1} / {:.1} ns | {:.1} / {:.1} ns | {:.2} / {} | {} |\n",
            load * 100.0, f.mb, f.actual_load_pct, ram_delta,
            f.hit_ns, sf_270.hit_ns,
            f.miss_ns, sf_270.miss_ns,
            f.avg_probes, f.p99_probes, f.overflow_len,
        ));
    }

    // Table 3: Architectural Ablation at 270K (90% load)
    md.push_str("\n## 3. Architectural Ablation (N = 270,000, 90% Target Load)\n\n");
    md.push_str("| Variant | RAM | Hit | Miss | Insert Avg | Max Insert Spike |\n");
    md.push_str("|---|---:|---:|---:|---:|---:|\n");

    let f_scalar = bench_funnel(270_000, 0.90, 4, &hits_270, &misses_270);
    let f_swar = bench_funnel(270_000, 0.90, 8, &hits_270, &misses_270);
    let sf_dyn = bench_std::<FastBuildHasher>(270_000, &hits_270, &misses_270, false);
    let sf_pre = bench_std::<FastBuildHasher>(270_000, &hits_270, &misses_270, true);
    let ss_dyn = bench_std::<std::collections::hash_map::RandomState>(270_000, &hits_270, &misses_270, false);

    md.push_str(&format!(
        "| `FunnelMap` (`beta=4`, scalar tags, FastHash) | {:.2} MB | {:.1} ns | {:.1} ns | {:.1} ns | {:.1} µs |\n",
        f_scalar.mb, f_scalar.hit_ns, f_scalar.miss_ns, f_scalar.ins_ns, f_scalar.max_ins_us
    ));
    md.push_str(&format!(
        "| `FunnelMap` (`beta=8`, **SWAR 8-way**, FastHash) | {:.2} MB | {:.1} ns | {:.1} ns | {:.1} ns | {:.1} µs |\n",
        f_swar.mb, f_swar.hit_ns, f_swar.miss_ns, f_swar.ins_ns, f_swar.max_ins_us
    ));
    md.push_str(&format!(
        "| `std::HashMap` (dynamic resize, **FastHash**) | {:.2} MB | {:.1} ns | {:.1} ns | {:.1} ns | {:.1} µs |\n",
        sf_dyn.mb, sf_dyn.hit_ns, sf_dyn.miss_ns, sf_dyn.ins_ns, sf_dyn.max_ins_us
    ));
    md.push_str(&format!(
        "| `std::HashMap` (`with_capacity`, **FastHash**) | {:.2} MB | {:.1} ns | {:.1} ns | {:.1} ns | {:.1} µs |\n",
        sf_pre.mb, sf_pre.hit_ns, sf_pre.miss_ns, sf_pre.ins_ns, sf_pre.max_ins_us
    ));
    md.push_str(&format!(
        "| `std::HashMap` (dynamic resize, default SipHash) | {:.2} MB | {:.1} ns | {:.1} ns | {:.1} ns | {:.1} µs |\n",
        ss_dyn.mb, ss_dyn.hit_ns, ss_dyn.miss_ns, ss_dyn.ins_ns, ss_dyn.max_ins_us
    ));

    println!("{md}");
    fs::write("BENCHMARK_STUDY.md", &md).expect("failed to write BENCHMARK_STUDY.md");
    eprintln!("Saved DeepSeek-style ablation study to BENCHMARK_STUDY.md");
}
