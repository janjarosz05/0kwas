# Erdős 1095: clock model for the Erdős–Selfridge function g(k), tested on the 375 tabulated values (OEIS A003458).
# D(k) = prod_{p<=k} prod_{digits d of k in base p} (p-d)/p is the exact density of admissible n (Kummer + CRT).
# Model: g(k) is the first point of a "random" set of density D(k), so X_k = g(k) D(k) should be Exp(1).
import math, json
vals={int(a):int(b) for a,b in (l.split() for l in open('g_values.txt'))}
def primes(n): return [p for p in range(2,n+1) if all(p%d for d in range(2,int(p**.5)+1))]
def passes(p,n,k):
    while k:
        if k%p>n%p: return False
        n//=p;k//=p
    return True
def logD(k):
    s=0.0
    for p in primes(k):
        kk=k
        while kk: s+=math.log((p-kk%p)/p); kk//=p
    return s
def logL(k):
    return sum(math.log(p)*int(math.log(k)/math.log(p)+1e-12) for p in primes(k))
bad=[k for k,v in vals.items() if v<=k+1 or not all(passes(p,v,k) for p in primes(k))]
print("tabulated values failing the digit rule:",bad)
def g(k,lim):
    P=primes(k); n=k+2
    while n<lim:
        if all(passes(p,n,k) for p in P): return n
        n+=1
print("brute-force mismatches for k<=40:",[k for k in range(2,41) if g(k,10**6)!=vals[k]])
X={k:math.exp(math.log(v)+logD(k)) for k,v in vals.items() if k>=2}
def stats(ks,label):
    xs=sorted(X[k] for k in ks); n=len(xs)
    ks_stat=max(max(abs((i+1)/n-(1-math.exp(-x))),abs(i/n-(1-math.exp(-x)))) for i,x in enumerate(xs))
    mean=sum(xs)/n; med=xs[n//2]
    print(f"{label}: n={n} mean X={mean:.3f} (Exp(1): 1) median={med:.3f} (0.693) max={xs[-1]:.2f} (expected about {math.log(n):.2f}) min={xs[0]:.4f} (about {1/n:.4f}) KS={ks_stat:.3f} (5% critical {1.36/math.sqrt(n):.3f})")
    return dict(n=n,mean=mean,median=med,max=xs[-1],min=xs[0],ks=ks_stat)
out={}
for a,b in [(2,375),(2,50),(51,100),(101,200),(201,375)]:
    out[f"{a}-{b}"]=stats(range(a,b+1),f"k in [{a},{b}]")
# rms error of log10 g(k) against the model log10(1/D)
for a,b in [(2,50),(51,100),(101,200),(201,375)]:
    e=[math.log10(X[k]) for k in range(a,b+1)]
    print(f"k in [{a},{b}]: mean log10(g D) = {sum(e)/len(e):+.3f} (Exp(1): -0.251), sd = {(sum((x-sum(e)/len(e))**2 for x in e)/len(e))**.5:.3f} (0.557)")
# lcm conjecture g(k) < L_k
viol=[k for k,v in vals.items() if k>=2 and math.log(v)>=logL(k)]
print("k with g(k) >= lcm(1..k):",viol)
print("model P(g(k) >= L_k) = exp(-L_k D(k)); -log10 of it (i.e. L_k D(k)/ln 10) for k=10,20,30,50,100:",[round(math.exp(logL(k)+logD(k))/math.log(10),1) for k in (10,20,30,50,100)])
print("sum over k>=31 of P(g>=L_k) <= ",sum(math.exp(-math.exp(logL(k)+logD(k))) for k in range(31,400)))
print("small k: L_k*D(k) for k=2..30:",[round(math.exp(logL(k)+logD(k)),2) for k in range(2,31)])
# growth: log g(k) vs k/log k, and model
for k in (50,100,150,200,250,300,350,375):
    print(f"k={k}: log10 g={math.log10(vals[k]):.2f}  model log10(1/D)={-logD(k)/math.log(10):.2f}  (log g)/(k/log k)={math.log(vals[k])/(k/math.log(k)):.3f}")
# predictions for k beyond the table
print("predicted log10 of median g(k) = log10(ln2 / D(k)):",{k:round((math.log(math.log(2))-logD(k))/math.log(10),1) for k in (376,400,500,1000,2000)})
rat=[math.log10(vals[k+1]/vals[k]) for k in range(2,375)]
print("log10 g(k+1)/g(k): max %.2f at k=%d, min %.2f at k=%d"%(max(rat),rat.index(max(rat))+2,min(rat),rat.index(min(rat))+2))
mr=[(logD(k)-logD(k+1))/math.log(10) for k in range(2,375)]
import statistics
print("correlation of log g(k+1)/g(k) with model log D(k)/D(k+1): %.3f"%statistics.correlation(rat,mr))
json.dump(out,open('model1095.json','w'),indent=1)
