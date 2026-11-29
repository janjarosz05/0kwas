# Clock model for Erdős 680 and 681 (no fitted parameter).
# Clocks p <= 13 are treated exactly through the class of n modulo Q = 30030.  Clocks 13 < p <= y are treated as
# independent with survival (1 - 1/p), and the product is corrected by Buchstab's function (omega(u) e^gamma,
# u = log n / log y), which is the classical correction of the independent-clock (Mertens) density when y is not small.
import numpy as np, math, sys, json
G=0.5772156649015329
Q=30030; SM=[2,3,5,7,11,13]
def primes_upto(N):
    s=np.ones(N+1,bool); s[:2]=False
    for i in range(2,int(N**.5)+1):
        if s[i]: s[i*i::i]=False
    return np.nonzero(s)[0]
PR=primes_upto(2_000_000)
LOGC=np.concatenate([[0.0],np.cumsum(np.log1p(-1.0/PR))])        # log prod_{p<=x}(1-1/p)
def logmert(y):                                                  # log prod_{13<p<=y}(1-1/p)
    i=np.searchsorted(PR,y,side='right'); return LOGC[i]-LOGC[6] if y>13 else 0.0
# Buchstab omega on a grid: u*omega(u) = 1 on [1,2], (u omega)' = omega(u-1)
H=1e-3; UG=np.arange(1,12+H,H); W=np.zeros_like(UG); m=int(round(1/H))
W[:m+1]=1/UG[:m+1]
uw=UG[m]*W[m]
for i in range(m+1,len(UG)):
    uw+=H*0.5*(W[i-m-1]+W[i-m]); W[i]=uw/UG[i]
def omega(u):
    if u<1: return 0.0
    if u>=12: return math.exp(-G)
    return float(np.interp(u,UG,W))
def corr(n,y): return omega(math.log(n)/math.log(y))*math.exp(G)
R=np.arange(Q)
def cop(x,ps):
    ok=np.ones(len(x),bool)
    for p in ps: ok&=(x%p!=0)
    return ok
# ---------- 680 ----------
def delta680(n,K):
    """matrix D[r,k-1] = model probability that k is good for n in class r mod Q (n ~ given size)"""
    D=np.zeros((Q,K))
    for k in range(1,K+1):
        y=k*k+1
        if y>=n+k: break
        ps=[p for p in SM if p<=y]
        D[:,k-1]=cop(R+k,ps)*math.exp(logmert(y))*(corr(n,y) if y>13 else 1.0)
    return D
def least_k_dist(n,K):
    D=delta680(n,K); S=np.cumprod(1-D,axis=1)                    # S[:,k-1] = P(no good k' <= k)
    prev=np.concatenate([np.ones((Q,1)),S[:,:-1]],axis=1)
    return (prev*D).mean(axis=0), S.mean(axis=0)                 # P(least = k), P(least > k)
def pbad680(n):
    K=int(math.isqrt(n))+2; r=n%Q; pr=1.0
    for k in range(1,K+1):
        y=k*k+1
        if y>=n+k: break
        ps=[p for p in SM if p<=y]
        if all((r+k)%p for p in ps): pr*=1-min(1.0,math.exp(logmert(y))*(corr(n,y) if y>13 else 1.0))
    return pr
# ---------- 681 ----------
PBIG=PR[(PR>13)]
def hl_tail(d):                                                  # prod_{p>13} c_p for the pair (m, m+d), d even
    p=PBIG.astype(float); div=(d%PBIG==0)
    c=np.where(div,1/(1-1/p),(1-2/p)/(1-1/p)**2); return float(np.prod(c))
CL681=R[cop(R+1,SM)]
def pbad681(n,KM=None):
    """model P(n bad for 681 | n+1 prime), averaged over classes mod Q"""
    lg=math.log(n); surv=np.ones(len(CL681)); k=3; qf=Q/np.prod([p-1 for p in SM])
    while k**4<n:
        y=k*k; d=k-1
        ps=[p for p in SM if p<=y]
        pb=PBIG[PBIG<=y]; fac=np.where(d%pb==0,1.0,(pb-2.0)/(pb-1.0)).prod() if len(pb) else 1.0
        S=cop(CL681+k,ps)*fac*(corr(n,y) if y>13 else 1.0)
        P=cop(CL681+k,SM)*qf/lg*hl_tail(d)
        surv*=1-np.clip(S-P,0,1); k+=2
    return float(surv.mean())
if __name__=="__main__":
    out={}
    # (1) least-k histogram for n <= N (680), N from argv; observed histogram read from a file "hist ..." line
    N=float(sys.argv[1]); obs={}
    for line in open(sys.argv[2]):
        if line.startswith("hist"):
            for t in line.split()[1:]:
                k,c=t.split(":"); obs[int(k)]=obs.get(int(k),0)+int(c)
    tot=sum(obs.values()); K=420
    grid=np.geomspace(N/200,N,24); wts=np.gradient(grid); wts/=wts.sum()
    pk=np.zeros(K); tail=np.zeros(K)
    for n,w in zip(grid,wts):
        a,b=least_k_dist(n,K); pk+=w*a; tail+=w*b
    print(f"680: least good k for n <= {N:.0e}; observed total {tot}")
    print(" k   observed   predicted  ratio")
    for k in [1,2,4,6,8,10,12,14,16,18,20,24,30,36,40,50,60,70,80,90,100,120]:
        o=obs.get(k,0); p=pk[k-1]*tot; print(f"{k:3d} {o:10d} {p:11.1f}  {o/p if p else float('nan'):.3f}")
    print(" K   observed #(least k > K)   predicted   ratio")
    rows=[]
    for Kc in [20,40,60,80,100,120,140,160,180,200,220,240,260,280,300]:
        o=sum(c for k,c in obs.items() if k>Kc); p=tail[Kc-1]*tot; rows.append((Kc,o,p)); print(f"{Kc:3d} {o:10d} {p:12.2f}  {o/p if p else float('nan'):.3f}")
    out["tail"]=rows
    json.dump(out,open("model680_%s.json"%sys.argv[1],"w"))
