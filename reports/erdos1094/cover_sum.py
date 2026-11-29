#!/usr/bin/env python3
"""Reach of the exact counting criterion `Erdos1093.not_exc_of_count_sum` for Erdős problem 1094.

For given k and n >= 2k the criterion applies if for some B <= k
    sum_{q = n//B}^{2n//k} max(0, (n-k)//(q-1) - n//(q+1))  <  #{primes in (k//2, B]}.
T(k) = largest T such that the criterion applies to every n in [2k, T].
Also prints w(k) = least n >= 2k such that no prime p in (k/2, k] divides C(n,k) (n mod p >= k - p for all of
them); the criterion can never reach beyond w(k) - 1.
Usage: python3 cover_sum.py k1 k2 ...     (pure Python + numpy)"""
import sys, math
import numpy as np

def primes_upto(n):
    s = np.ones(n + 1, dtype=bool); s[:2] = False
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i * i::i] = False
    return s

def reach(k, cap, want_w=True):
    s = primes_upto(k)
    pi = np.cumsum(s).astype(np.int64)
    half = k // 2
    hp = np.nonzero(s)[0]; hp = hp[hp > half].astype(np.int64)
    T = None; w = None if want_w else -1
    n = 2 * k
    while n <= cap and (T is None or w is None):
        if T is None:
            qhi = (2 * n) // k; qlo = n // k
            q = np.arange(qlo, qhi + 1, dtype=np.int64)
            ln = np.maximum(0, (n - k) // (q - 1) - n // (q + 1))
            suf = np.cumsum(ln[::-1])[::-1]          # sum over q' >= q
            B = np.minimum(k, n // q)
            c = pi[B] - pi[half]
            if not (c > suf).any():
                T = n - 1
        if w is None:
            if ((n % hp) >= (k - hp)).all():
                w = n
        n += 1
    return T, w

for a in sys.argv[1:]:
    k = int(a)
    cap = k * k
    T, w = reach(k, cap, want_w=(k <= 1500))
    f = lambda x: 'none up to k^2' if x is None else ('not computed' if x == -1 else str(x))
    r = '' if T is None else f"T ln k / k^2 = {T * math.log(k) / k ** 2:.4f}, T/k = {T / k:.1f}"
    print(f"k = {k}: T = {f(T)}  ({r});  w = {f(w)}")
