#!/usr/bin/env python3
"""Erdős #1094, the half n < k^2, fast version.

Same question as below_square.py: list every n with 2k <= n < k^2 such that no prime
p <= k divides C(n, k).  Here the candidates come from the TWO smallest primes
p1 < p2 above k/2: n mod p_i must lie in [k - p_i, p_i - 1], which leaves
(2*p1 - k)*(2*p2 - k) residue pairs modulo p1*p2 > k^2/4, so at most four lifts of each
pair lie below k^2.  The candidates are then filtered by the other primes of (k/2, k]
and survivors are tested exactly (Kummer) for every prime p <= k.

Usage: below_square_crt.py K [K0]   (default K0 = 2; k with fewer than two primes in
(k/2, k] are handled by a direct scan).  Needs numpy only.
"""
import sys
import numpy as np


def primes_upto(n):
    s = np.ones(n + 1, dtype=bool)
    s[:2] = False
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = False
    return np.nonzero(s)[0].astype(np.int64)


def kummer_free(n, k, ps):
    for p in ps:
        a, b = n, k
        while b:
            if a % p < b % p:
                return False
            a //= p
            b //= p
    return True


def main():
    K = int(sys.argv[1])
    K0 = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    allp = primes_upto(K)
    found = []
    cand_total = 0
    surv_total = 0
    max_cand = 0
    lifts = np.arange(4, dtype=np.int64)
    for k in range(K0, K + 1):
        lo = int(np.searchsorted(allp, k // 2, side="right"))
        hi = int(np.searchsorted(allp, k, side="right"))
        kk = k * k
        if hi - lo < 2:
            n = np.arange(2 * k, kk, dtype=np.int64)
            rest = allp[lo:hi]
        else:
            p1 = int(allp[lo])
            p2 = int(allp[lo + 1])
            r1 = np.arange(k - p1, p1, dtype=np.int64)
            r2 = np.arange(k - p2, p2, dtype=np.int64)
            inv = pow(p1, -1, p2)
            t = ((r2[None, :] - r1[:, None]) % p2) * inv % p2
            n0 = (r1[:, None] + p1 * t).ravel()
            n = (n0[None, :] + (p1 * p2) * lifts[:, None]).ravel()
            n = n[(n >= 2 * k) & (n < kk)]
            rest = allp[lo + 2:hi]
        cand_total += n.size
        if n.size > max_cand:
            max_cand = n.size
        for p in rest:
            if n.size == 0:
                break
            p = int(p)
            n = n[n % p >= k - p]
        surv_total += n.size
        if n.size:
            small = [int(x) for x in allp[:hi]]
            for x in n:
                if kummer_free(int(x), k, small):
                    found.append((int(x), k))
    found.sort(key=lambda t: (t[1], t[0]))
    for n, k in found:
        print(f"exception n={n} k={k}")
    print(f"k in [{K0}, {K}]: {len(found)} exceptions with 2k <= n < k^2; candidates {cand_total} "
          f"(largest batch {max_cand}), left after all primes of (k/2, k] {surv_total}")


if __name__ == "__main__":
    main()
