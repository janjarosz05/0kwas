#!/usr/bin/env python3
"""Numerical check of the statements in the note on the family C(M_k + k - 1, k) (arXiv:2609.25042).

For 2 <= k <= K (default 60):
  * v_p(C(M_k + k - 1, k)) = r_p - v_p(k) >= 1 for every prime p <= k, where p^(r_p - 1) <= k < p^(r_p);
  * the window {M_k, ..., M_k + k - 1} contains exactly one k-smooth number (M_k itself);
  * C(M_k + k, k) (and, for k >= 3, C(M_k - 1, k)) have no prime factor <= k and no k-smooth term.
Pure Python, no dependencies.  Usage: python3 check_family.py [K]
"""
import sys
from math import comb

def primes_upto(n):
    return [p for p in range(2, n + 1) if all(p % d for d in range(2, int(p ** 0.5) + 1))]

def r_exp(p, k):
    r, t = 0, 1
    while t <= k:
        t *= p
        r += 1
    return r

def big_m(k):
    m = 1
    for p in primes_upto(k):
        m *= p ** r_exp(p, k)
    return m

def vp(n, p):
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c

def smooth_count(lo, hi, ps):
    cnt = 0
    for x in range(lo, hi + 1):
        y = x
        for p in ps:
            while y % p == 0:
                y //= p
        cnt += (y == 1)
    return cnt

def main():
    K = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    for k in range(2, K + 1):
        ps = primes_upto(k)
        m = big_m(k)
        n = m + k - 1
        c = comb(n, k)
        for p in ps:
            assert vp(c, p) == r_exp(p, k) - vp(k, p) >= 1, (k, p)
        assert smooth_count(n - k + 1, n, ps) == 1, k
        for nn in ((m + k, m - 1) if k >= 3 else (m + k,)):
            cc = comb(nn, k)
            assert all(cc % p for p in ps), (k, nn)
            assert smooth_count(nn - k + 1, nn, ps) == 0, (k, nn)
    print(f"checked 2 <= k <= {K}: every prime p <= k divides C(M_k + k - 1, k), with exponent r_p - v_p(k)")
    for k in (2, 3, 4, 5):
        m = big_m(k)
        print(f"k = {k}: M_k = {m}, C({m + k - 1}, {k}) = {comb(m + k - 1, k)}")

if __name__ == "__main__":
    main()
