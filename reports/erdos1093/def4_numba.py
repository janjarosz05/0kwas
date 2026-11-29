"""Port of def4.c (Erdős 1093/1094: all pairs (n,k), n >= 2k, with deficiency >= 1, over ALL n, for one k).

Algorithm identical to def4.c: for each start index i, the smooth term m = n - i ranges over the divisors of L_k allowed
by Lemma B (exponent bounds per prime from the digits of i and k); the divisors are walked depth-first (odometer) while
only the residues of m modulo the first T test moduli p^L are carried; a candidate passing those T clocks is rebuilt as an
exact Python integer and tested fully (admissible at every prime <= k, no smooth term before i, deficiency counted).
Differences, none affecting the output: arbitrary-precision integers instead of unsigned _BitInt(256), so no index is
skipped (def4.c prints OVERFLOW when log2(m) could exceed 250; here such i are noted as WIDE and searched normally);
T is a parameter (default 12 instead of 5): more cheap clocks before the exact test, same final test.
usage: python def4_numba.py k [T]   prints "k n deficiency" per pair, then "DONE k pairs tests".
"""
import sys, math, time
import numpy as np
from numba import njit

@njit(cache=True)
def passes_small(r, p, k):
    kk = k
    while kk:
        if kk % p > r % p:
            return False
        r //= p
        kk //= p
    return True

@njit(cache=True)
def walk(i, k, q, am, tm, tp, out, cap):
    """Odometer over exponent vectors e (0 <= e[z] <= am[z]); returns (#leaves, #candidates written to out)."""
    nq = q.size; nt = tm.size
    pre = np.empty((nq + 1, nt), np.int64)
    for j in range(nt):
        pre[0, j] = 1 % tm[j]
    for z in range(nq):
        for j in range(nt):
            pre[z + 1, j] = pre[z, j]
    e = np.zeros(nq, np.int64)
    leaves = 0; nc = 0
    while True:
        leaves += 1
        ok = True
        for j in range(nt):
            r = (pre[nq, j] + i) % tm[j]
            if not passes_small(r, tp[j], k):
                ok = False
                break
        if ok:
            if nc < cap:
                for z in range(nq):
                    out[nc, z] = e[z]
            nc += 1
        z = nq - 1
        while z >= 0:
            if e[z] < am[z]:
                e[z] += 1
                for j in range(nt):
                    pre[z + 1, j] = (pre[z + 1, j] * q[z]) % tm[j]
                for z2 in range(z + 1, nq):
                    e[z2] = 0
                    for j in range(nt):
                        pre[z2 + 1, j] = pre[z2, j]
                break
            z -= 1
        if z < 0:
            return leaves, nc

@njit(cache=True)
def walk2(i, nA, q, am, tm, good, innerR, innerE, outA, outB, cap):
    """Same leaves as walk(), split: outer odometer over levels < nA, inner list over levels >= nA
    (innerR[b, j] = residue of the inner product mod tm[j]); clock j passes iff good[j, r]."""
    nt = tm.size; nb = innerR.shape[0]
    pre = np.empty((nA + 1, nt), np.int64)
    for j in range(nt):
        pre[0, j] = 1 % tm[j]
    for z in range(nA):
        for j in range(nt):
            pre[z + 1, j] = pre[z, j]
    e = np.zeros(max(nA, 1), np.int64)
    leaves = 0; nc = 0
    while True:
        p0 = pre[nA, 0]; m0 = tm[0]
        for b in range(nb):
            r = (p0 * innerR[b, 0] + i) % m0
            if good[0, r]:
                ok = True
                for j in range(1, nt):
                    rj = (pre[nA, j] * innerR[b, j] + i) % tm[j]
                    if not good[j, rj]:
                        ok = False
                        break
                if ok:
                    if nc < cap:
                        for z in range(nA):
                            outA[nc, z] = e[z]
                        outB[nc] = b
                    nc += 1
        leaves += nb
        z = nA - 1
        while z >= 0:
            if e[z] < am[z]:
                e[z] += 1
                for j in range(nt):
                    pre[z + 1, j] = (pre[z + 1, j] * q[z]) % tm[j]
                for z2 in range(z + 1, nA):
                    e[z2] = 0
                    for j in range(nt):
                        pre[z2 + 1, j] = pre[z2, j]
                break
            z -= 1
        if z < 0:
            return leaves, nc

def main():
    global MODE
    k = int(sys.argv[1]); T = int(sys.argv[2]) if len(sys.argv) > 2 else 10 ** 6   # default: every prime <= k is a clock
    MODE = sys.argv[3] if len(sys.argv) > 3 else "split"
    pr = [p for p in range(2, k + 1) if all(p % d for d in range(2, int(p ** 0.5) + 1))]
    ex = []
    for p in pr:
        e = 0; t = p
        while t <= k:
            e += 1; t *= p
        ex.append(e)
    ordp = [p for p in pr if 2 * p > k] + [p for p in reversed(pr) if 2 * p <= k]
    nt = min(len(pr), T)
    tm = []; tp = []
    for j in range(nt):
        p = ordp[j]; M = p
        while M <= k: M *= p
        tm.append(M); tp.append(p)
    tm = np.array(tm, np.int64); tp = np.array(tp, np.int64)

    def passes_big(n, p):
        kk = k
        while kk:
            if kk % p > n % p: return False
            n //= p; kk //= p
        return True
    def admissible(n):
        return all(passes_big(n, p) for p in ordp)
    def smooth(m):
        if m == 0: return False
        for p in pr:
            while m % p == 0: m //= p
        return m == 1

    found = 0; tests = 0; cap = 1 << 16
    out = np.zeros((cap, len(pr)), np.int64)
    MT = int(tm.max())
    good = np.zeros((nt, MT), np.bool_)
    for j in range(nt):
        for r in range(int(tm[j])):
            good[j, r] = passes_small(r, int(tp[j]), k)
    INNER = 1 << 14

    def split_walk(i, qs, ams):
        """Exponent vectors of all leaves passing the T clocks, via walk2 (same set as walk)."""
        nq = len(qs)
        nA = nq; prod = 1
        while nA > 0 and prod * (ams[nA - 1] + 1) <= INNER:
            nA -= 1; prod *= ams[nA] + 1
        innerE = np.zeros((1, 0), np.int64)
        innerR = np.ones((1, nt), np.int64) % tm[None, :]
        for z in range(nA, nq):          # odometer order: earlier level varies slowest
            a = ams[z] + 1
            pw = np.array([[pow(qs[z], e, int(tm[j])) for j in range(nt)] for e in range(a)], np.int64)
            innerR = (innerR[:, None, :] * pw[None, :, :] % tm[None, None, :]).reshape(-1, nt)
            ev = np.repeat(np.arange(a, dtype=np.int64)[None, :], innerE.shape[0], axis=0).reshape(-1, 1)
            innerE = np.concatenate([np.repeat(innerE, a, axis=0), ev], axis=1)
        q = np.array(qs[:nA] if nA else [1], np.int64); am = np.array(ams[:nA] if nA else [0], np.int64)
        capl = cap
        while True:
            outA = np.zeros((capl, max(nA, 1)), np.int64); outB = np.zeros(capl, np.int64)
            leaves, nc = walk2(i, nA, q, am, tm, good, innerR, innerE, outA, outB, capl)
            if nc <= capl: break
            capl = nc
        rows = [list(outA[c, :nA]) + list(innerE[outB[c]]) for c in range(nc)]
        return leaves, rows
    for i in range(k):
        qs = []; ams = []; lg = 0.0
        for p, e in zip(pr, ex):
            a = 0; kk = k; ii = i
            while a < e and ii % p >= kk % p:
                a += 1; ii //= p; kk //= p
            if a:
                qs.append(p); ams.append(a); lg += a * math.log2(p)
        if lg > 250:
            print(f"WIDE {k} {i} {lg:.0f}", flush=True)
        if MODE == "split":
            leaves, rows = split_walk(i, qs, ams)
        else:
            q = np.array(qs, np.int64); am = np.array(ams, np.int64)
            leaves, nc = walk(i, k, q, am, tm, tp, out, cap)
            if nc > cap:                       # buffer too small: redo this i with a bigger buffer
                out2 = np.zeros((nc, len(pr)), np.int64)
                leaves, nc = walk(i, k, q, am, tm, tp, out2, nc)
                rows = out2[:nc]
            else:
                rows = out[:nc]
        tests += leaves
        for row in rows:
            m = 1
            for z in range(len(qs)):
                m *= qs[z] ** int(row[z])
            n = m + i
            if n < 2 * k or not admissible(n):
                continue
            if any(smooth(n - i2) for i2 in range(i)):
                continue
            d = sum(1 for i2 in range(k) if smooth(n - i2))
            print(f"{k} {n} {d}", flush=True)
            found += 1
    print(f"DONE {k} {found} {tests:.3g}", flush=True)

if __name__ == "__main__":
    main()
