# funnel-map

Safe Rust implementation (with Python bindings and a Dafny 4 specification) of **Funnel Hashing** from Farach-Colton, Krapivin, and Kuszmaul (2025), [*Optimal Bounds for Open Addressing Without Reordering*](https://arxiv.org/abs/2501.02305).

## Overview

Funnel Hashing partitions an open-addressed hash table into geometrically shrinking levels (allocated lazily) plus a small overflow table. Keys never move after insertion, allowing 85–95% load factors without power-of-two resize spikes.

This implementation uses:
- Separate 1-byte fingerprint tags (`0` = empty, `0x80 | 7-bit fp` = occupied) and flat `(K, V)` arrays (17 bytes/slot for `(i64, i64)`).
- 8-way SWAR (`u64`) tag matching (`beta = 8`) with zero `unsafe`.
- A compact open-addressed overflow table.

## Benchmarks

Reproducible benchmark suite in [`BENCHMARK_STUDY.md`](BENCHMARK_STUDY.md) (`cargo run --release --example profile_study`), comparing `FunnelMap` against `std::collections::HashMap` (`hashbrown`) using the **same `FastHasher`** as well as Rust's default SipHash:

| Variant (`N = 270,000`, 90% target load) | Backing RAM | Hit | Miss | Insert Avg | Max Insert Spike |
|---|---:|---:|---:|---:|---:|
| `FunnelMap` (`beta=4`, scalar tags, FastHash) | 4.86 MB (−42.8%) | 22.3 ns | 33.3 ns | 48.0 ns | 57.1 µs |
| `FunnelMap` (`beta=8`, SWAR 8-way, FastHash) | 4.86 MB (−42.8%) | 14.7 ns | 25.1 ns | 49.3 ns | 56.4 µs |
| `std::HashMap` (dynamic, FastHash) | 8.50 MB | 9.0 ns | 2.9 ns | 46.6 ns | 1,087.5 µs |
| `std::HashMap` (`with_capacity`, FastHash) | 8.50 MB | 5.2 ns | 2.7 ns | 39.9 ns | 26.9 µs |
| `std::HashMap` (dynamic, default SipHash) | 8.50 MB | 27.5 ns | 8.0 ns | 56.0 ns | 1,564.3 µs |

**Summary:**
- **Memory & tail spikes:** Saves 15–47% RAM across `10K → 1M` keys and avoids stop-the-world 2× rehash pauses (`167 µs` vs `12.3 ms` max insert spike at 1M keys).
- **Lookup latency:** On the same hasher, SIMD `hashbrown` is ~1.3–2.2× faster on hits and 5–8× faster on misses. For general-purpose Rust maps without memory pressure, `std::collections::HashMap` remains the better default.

## Verification

- **Dafny 4 (`spec/invariants.dfy`, Z3):** Proves `KeyUniqueness`, `PrefixFullness` (no empty slot before a stored key in any earlier level), `NoReorderingExceptKey`, and early-termination soundness of `Lookup` with zero `assume` or `{:axiom}`.
- **Rust (`src/lib.rs`, `proptest`):** Differential testing against `std::collections::HashMap` plus runtime checks of `PrefixFullness` and `KeyUniqueness`.
- **Scope note:** Dafny verifies the discrete structural invariants; probabilistic probe-complexity bounds are proved in `arXiv:2501.02305` under uniform hashing. See [`AUDIT_DOSSIER.md`](AUDIT_DOSSIER.md) for implementation details and differences from the paper's two-choice overflow array.

## Usage

```bash
# Formal verification
dafny verify spec/invariants.dfy

# Rust tests and benchmarks
cargo clippy --all-targets -- -D warnings
cargo test --release
cargo run --release --example profile_study

# Python bindings (PyO3 / maturin)
pip install maturin pytest
maturin develop --release
pytest -q
python3 benches/bench_python.py
```

## References

See [`CITATION.cff`](CITATION.cff) for citation metadata.
- Farach-Colton, M., Krapivin, A., & Kuszmaul, W. (2025). *Optimal Bounds for Open Addressing Without Reordering*. [`arXiv:2501.02305`](https://arxiv.org/abs/2501.02305).
- Yao, A. C.-C. (1985). *Uniform Hashing is Optimal*. Journal of the ACM, 32(3).
- Knuth, D. E. (1998). *The Art of Computer Programming, Vol. 3*.
- Pagh, R., & Rodler, F. F. (2004). *Cuckoo Hashing*. Journal of Algorithms.

## License

MIT
