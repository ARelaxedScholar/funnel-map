# `funnel-map` v0.3 — Apples-to-Apples Ablation & Performance Study

Compares **`FunnelMap` (FastHash, 0 `unsafe`)** against both **`Std(FastHash)`** (exact same hash function, apples-to-apples) and **`Std(SipHash)`** (Rust default).

## 1. Scale Profile (90% Target Load — Same Hasher vs Default Hasher)

| N Keys | RAM: Funnel vs Std (Delta) | Hit: Funnel / Std(Fast) / Std(Sip) | Miss: Funnel / Std(Fast) / Std(Sip) | Insert: Funnel / Std(Fast) / Std(Sip) | Max Spike: Funnel / Std(Fast) |
|---:|---:|---:|---:|---:|---:|
| 10000 | 0.18 vs 0.27 MB (-32.2%) | 26.9 / 4.0 / 10.9 ns | 46.3 / 3.8 / 11.2 ns | 79.7 / 85.0 / 93.3 ns | 34.2 / 187.3 µs |
| 100000 | 1.80 vs 2.12 MB (-15.2%) | 27.3 / 7.1 / 12.4 ns | 46.4 / 6.1 / 11.2 ns | 81.6 / 63.2 / 62.5 ns | 48.8 / 1003.0 µs |
| 200000 | 3.60 vs 4.25 MB (-15.2%) | 13.7 / 6.4 / 13.0 ns | 24.7 / 5.5 / 14.6 ns | 53.1 / 50.2 / 55.7 ns | 77.2 / 1649.5 µs |
| 270000 | 4.86 vs 8.50 MB (-42.8%) | 14.3 / 10.9 / 24.0 ns | 25.2 / 3.1 / 7.6 ns | 53.6 / 59.2 / 63.9 ns | 138.4 / 3281.2 µs |
| 1000000 | 18.01 vs 34.00 MB (-47.0%) | 32.3 / 14.7 / 37.9 ns | 32.9 / 5.6 / 11.7 ns | 62.1 / 72.6 / 77.9 ns | 166.9 / 12302.2 µs |

## 2. Load-Factor Pareto Curve (N = 270,000, Same Hasher)

| Target Load | Funnel RAM | RAM vs Std | Hit: Funnel / Std(Fast) | Miss: Funnel / Std(Fast) | Probes (Avg / p99) | Overflow |
|---:|---:|---:|---:|---:|---:|---:|
| 75% | 5.84 MB (75%) | -31.3% | 14.3 / 8.6 ns | 17.2 / 2.8 ns | 7.99 / 25 | 19 |
| 85% | 5.15 MB (85%) | -39.4% | 13.3 / 8.6 ns | 20.6 / 2.8 ns | 9.59 / 33 | 675 |
| 90% | 4.86 MB (90%) | -42.8% | 14.3 / 8.6 ns | 24.6 / 2.8 ns | 10.62 / 41 | 3223 |
| 95% | 4.61 MB (95%) | -45.8% | 20.3 / 8.6 ns | 48.0 / 2.8 ns | 12.05 / 47 | 9602 |

## 3. Architectural Ablation (N = 270,000, 90% Target Load)

| Variant | RAM | Hit | Miss | Insert Avg | Max Insert Spike |
|---|---:|---:|---:|---:|---:|
| `FunnelMap` (`beta=4`, scalar tags, FastHash) | 4.86 MB | 22.3 ns | 33.3 ns | 48.0 ns | 57.1 µs |
| `FunnelMap` (`beta=8`, **SWAR 8-way**, FastHash) | 4.86 MB | 14.7 ns | 25.1 ns | 49.3 ns | 56.4 µs |
| `std::HashMap` (dynamic resize, **FastHash**) | 8.50 MB | 9.0 ns | 2.9 ns | 46.6 ns | 1087.5 µs |
| `std::HashMap` (`with_capacity`, **FastHash**) | 8.50 MB | 5.2 ns | 2.7 ns | 39.9 ns | 26.9 µs |
| `std::HashMap` (dynamic resize, default SipHash) | 8.50 MB | 27.5 ns | 8.0 ns | 56.0 ns | 1564.3 µs |
