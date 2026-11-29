# Erdős 1094 from the complete deficiency list.  If (n,k) is an exception of #1094 (n >= 2k, least prime factor of
# C(n,k) > max(n/k, k)), then C(n,k) is admissible and m = k*floor(n/k) is a term of n-k+1..n all of whose primes are
# <= n/k and divide C(n,k) unless they are <= k; so m is k-smooth and (n,k) has deficiency >= 1.  Hence every exception
# with k <= 125 is in all_125.txt.  Test each listed pair exactly.
import sys
def mr(n):
    if n<2: return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53):
        if n%p==0: return n==p
    d=n-1; s=0
    while d%2==0: d//=2; s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53):
        x=pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True
def primes(n): return [p for p in range(2,n+1) if all(p%d for d in range(2,int(p**.5)+1))]
exc=[]
for l in open('all_125.txt'):
    k,n,d=map(int,l.split()); P=primes(k); B=max(n//k,k); ok=True
    if B>k:
        for i in range(k):
            c=n-i
            for p in P:
                while c%p==0: c//=p
            # c has only primes > k; p | C(n,k) for each such prime; need all of them > n/k
            if c==1: continue
            if c<=n//k: ok=False; break
            if not mr(c):
                # composite: smallest prime factor <= sqrt(c); if sqrt(c) <= n/k it is a forbidden prime
                if c<= (n//k)**2: ok=False; break
                else: print("undecided",n,k,c); ok=False; break
    if ok: exc.append((n,k))
print(len(exc),sorted(exc))
known={(7,3),(13,4),(14,4),(23,5),(44,8),(46,10),(47,10),(47,11),(62,6),(74,10),(94,10),(95,10),(241,16),(284,28)}
print("equals the 14 known exceptions:",set(exc)==known)
