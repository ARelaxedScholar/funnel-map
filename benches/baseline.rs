use criterion::{black_box, criterion_group, criterion_main, Criterion};
use funnel_map::FunnelMap;
use std::collections::HashMap;
use std::mem::size_of;

fn bench_funnel_vs_std_hashmap(c: &mut Criterion) {
    // 270,000 items sits right past a power-of-2 doubling boundary (262,144 -> 524,288)
    // where standard power-of-two hash tables waste nearly half their backing RAM.
    let n: usize = 270_000;
    let mut funnel = FunnelMap::with_capacity_and_beta((n as f64 / 0.90) as usize, 8);
    let mut std_map: HashMap<i64, i64> = HashMap::new();

    for i in 0..n as i64 {
        let _ = funnel.insert(i, i.wrapping_mul(7));
        std_map.insert(i, i.wrapping_mul(7));
    }

    let f_stats = funnel.stats();
    // hashbrown allocates a power-of-two bucket table >= capacity * 8 / 7.
    let std_backing_buckets = ((std_map.capacity() * 8) / 7).next_power_of_two();
    let std_bytes = std_backing_buckets * (size_of::<(i64, i64)>() + 1);
    let savings_pct = (1.0 - (f_stats.allocated_bytes as f64 / std_bytes as f64)) * 100.0;

    eprintln!(
        "\n[MEMORY @ {n} items] FunnelMap: {:.2} MB (load={:.1}%, overflow={}) | std::HashMap: {:.2} MB ({std_backing_buckets} buckets) | RAM saved: {:.1}%\n",
        f_stats.allocated_bytes as f64 / 1_048_576.0,
        f_stats.load_factor_allocated * 100.0,
        f_stats.overflow_len,
        std_bytes as f64 / 1_048_576.0,
        savings_pct,
    );

    c.bench_function("funnel_map_lookup_270k", |b| {
        b.iter(|| {
            let mut sum = 0i64;
            for i in (0..n as i64).step_by(17) {
                if let Some(&v) = funnel.get(black_box(&i)) {
                    sum = sum.wrapping_add(v);
                }
            }
            black_box(sum)
        })
    });

    c.bench_function("std_hashmap_lookup_270k", |b| {
        b.iter(|| {
            let mut sum = 0i64;
            for i in (0..n as i64).step_by(17) {
                if let Some(&v) = std_map.get(black_box(&i)) {
                    sum = sum.wrapping_add(v);
                }
            }
            black_box(sum)
        })
    });
}

criterion_group!(benches, bench_funnel_vs_std_hashmap);
criterion_main!(benches);
