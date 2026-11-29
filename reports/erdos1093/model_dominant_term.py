import math,sys
exec(open(__file__.replace('model_dominant_term','model_bands')).read().split('for k in map')[0])
PR=primes(2100000)
import bisect
def T(k,i):
    lg=0
    for p in PR[:bisect.bisect_right(PR,k)]:
        s=sfac(p,k,i)
        if s<=0: return -1e18
        lg+=math.log(s)
    return lg
for k0 in [3000,10000,20000,30000,50000,70000,100000,200000,500000,1000000,2000000]:
    vals=[]
    for k in range(k0,k0+40,2):
        vals.append(max(T(k,k//2-1),T(k,k//2)))
    vals.sort()
    kl=k0/math.log(k0)
    print(k0,'log10 term: min %.1f median %.1f max %.1f'%(vals[0]/2.3026,vals[len(vals)//2]/2.3026,vals[-1]/2.3026),' median/(k/logk)=%.4f'%(vals[len(vals)//2]/kl),flush=True)
