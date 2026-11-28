import sys
from math import comb
def primes(n): return [p for p in range(2,n+1) if all(p%d for d in range(2,int(p**.5)+1))]
def check(k,n):
    P=primes(k); c=comb(n,k)
    nodiv=all(c%p for p in P)
    sm=[]
    for i in range(k):
        m=n-i
        for p in P:
            while m%p==0: m//=p
        if m==1: sm.append(i)
    return nodiv,sm
if __name__=="__main__":
    for l in sys.stdin:
        t=l.split()
        if len(t)==3 and t[0].isdigit():
            k,n=int(t[0]),int(t[1]); nd,sm=check(k,n)
            print(k,n,'no prime<=k divides C(n,k):',nd,'smooth i:',sm,'i/k=%s'%[round(i/k,2) for i in sm],'claimed def',t[2])
