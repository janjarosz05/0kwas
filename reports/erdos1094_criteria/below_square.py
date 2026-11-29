#!/usr/bin/env python3
"""Erdős #1094, the half n < k^2.

For 2k <= n < k^2 the pair (n, k) is an exception iff no prime p <= k divides C(n, k)
(then max(n/k, k) = k).  For a prime p in (k/2, k] this forces n mod p >= k - p.  The
smallest prime p1 above k/2 leaves only 2*p1 - k residues, so the candidates n = q*p1 + r
are few (about 4*(p1 - k/2)*k of the k^2 values); they are then filtered by the other
primes of (k/2, k] and the survivors are tested exactly with Kummer's theorem for every
prime p <= k.

Usage: below_square.py K [K0]     checks K0 <= k <= K (default K0 = 2), prints every
exception with n < k^2 and a summary line.  Needs numpy only.
"""
import sys
import numpy as np

CHUNK = 2_000_000   # candidates held in memory at once


def primes_upto(n):
    s = np.ones(n + 1, dtype=bool)
    s[:2] = False
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = False
    return np.nonzero(s)[0]


def kummer_free(n, k, ps):
    """True iff no prime of ps divides C(n, k): every base-p digit of k is <= that of n."""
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
    for k in range(K0, K + 1):
        lo = np.searchsorted(allp, k // 2, side="right")
        hi = np.searchsorted(allp, k, side="right")
        P = allp[lo:hi]
        p1 = int(P[0])
        r = np.arange(k - p1, p1, dtype=np.int64)
        nq = (k * k - 1) // p1 + 1
        step = max(1, CHUNK // r.size)
        small = None
        for q0 in range(0, nq, step):
            q = np.arange(q0, min(nq, q0 + step), dtype=np.int64)
            n = (q[:, None] * p1 + r[None, :]).ravel()
            n = n[(n >= 2 * k) & (n < k * k)]
            cand_total += n.size
            for p in P[1:]:
                if n.size == 0:
                    break
                p = int(p)
                n = n[n % p >= k - p]
            surv_total += n.size
            if n.size:
                if small is None:
                    small = [int(x) for x in allp[:hi]]
                for x in n:
                    if kummer_free(int(x), k, small):
                        found.append((int(x), k))
    found.sort(key=lambda t: (t[1], t[0]))
    for n, k in found:
        print(f"exception n={n} k={k}")
    print(f"k in [{K0}, {K}]: {len(found)} exceptions with 2k <= n < k^2; "
          f"candidates after the first prime {cand_total}, after all primes of (k/2, k] {surv_total}")


if __name__ == "__main__":
    main()
