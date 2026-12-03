# Adversarial Alignment & Attribution Audit Dossier — funnel-map

**Primary Paper:** Farach-Colton, Krapivin, & Kuszmaul (2025), *Optimal Bounds for Open Addressing Without Reordering* ([arXiv:2501.02305](https://arxiv.org/abs/2501.02305))

## 1. Zero-Trust Checklist for Reviewers
1. **No Verification Cheats:** Confirm `spec/invariants.dfy` contains zero `assume`, zero `{:axiom}`, and zero `{:verify false}`.
2. **Discrete-to-Discrete Refinement (Zero Float Gap):** Both `spec/invariants.dfy` and `src/lib.rs` operate on discrete keys, indices, and `Option<(K, V)>` slots. Floating-point arithmetic is used *only* in `with_capacity_and_beta` initial sizing and `stats()` telemetry—never in lookup/insert correctness.
3. **Lazy Allocation Refinement:** In `src/lib.rs`, unallocated levels (`slots: None`) correspond directly to all-`Empty` level sequences in `spec/invariants.dfy`. `get_with_probes` terminates immediately upon hitting `slots: None`, matching `Lookup`'s early termination on `Empty`.
4. **Overflow Array Scope:** `arXiv:2501.02305` uses a two-choice / uniform-probing overflow array for worst-case asymptotic bounds; this v0.1 uses a compact prefix-packed linear overflow array (matching the Dafny `PrefixFullness` overflow invariant) which is exact for correctness and fast for small overflow tails, while keeping worst-case overflow scan $O(|\text{overflow}|)$ rather than $O(\log \log n)$.
5. **Prior Art Attribution:** Confirm `CITATION.cff` and `README.md` credit Farach-Colton/Krapivin/Kuszmaul (2025) alongside Yao (1985), Knuth (1998), and Pagh & Rodler (2004).
