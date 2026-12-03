"""Head-to-head Python benchmark: FunnelDict vs CPython dict at 900,000 int keys."""

import sys
import time
from funnel_map import FunnelDict


def main() -> None:
    n = 900_000
    cap = int(n / 0.90)

    t0 = time.perf_counter()
    py_dict = {i: i * 3 for i in range(n)}
    t_py_ins = time.perf_counter() - t0

    t0 = time.perf_counter()
    f_dict = FunnelDict(capacity=cap, beta=4)
    for i in range(n):
        f_dict.insert(i, i * 3)
    t_f_ins = time.perf_counter() - t0

    # Lookup throughput
    t0 = time.perf_counter()
    s1 = sum(py_dict[i] for i in range(n))
    t_py_get = time.perf_counter() - t0

    t0 = time.perf_counter()
    s2 = sum(f_dict.get(i) for i in range(n))
    t_f_get = time.perf_counter() - t0
    assert s1 == s2

    py_mb = sys.getsizeof(py_dict) / (1024 * 1024)
    f_mb = f_dict.allocated_bytes() / (1024 * 1024)

    print(f"=== {n:,} Integer Keys ===")
    print(f"CPython dict : {py_mb:6.2f} MB (table only) | insert {t_py_ins:.3f}s | lookup {n / t_py_get / 1e6:.2f}M ops/s")
    print(f"FunnelDict   : {f_mb:6.2f} MB (load={f_dict.load_factor()*100:.1f}%) | insert {t_f_ins:.3f}s | lookup {n / t_f_get / 1e6:.2f}M ops/s")


if __name__ == "__main__":
    main()
