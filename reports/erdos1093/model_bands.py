import math,sys
def primes(n):
    s=bytearray([1])*(n+1); s[0:2]=b'\0\0'
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
def sfac(p,k,i):
    dk=[];di=[];kk=k;ii=i
    while kk: dk.append(kk%p);kk//=p;di.append(ii%p);ii//=p
    l=len(dk)+0
    # match emodel: l = number of digits such that p^l>k ... emodel uses l with p^(l-1)<=k
    s=0.0
    for a in range(l):
        if a>0 and di[a-1]<dk[a-1]: break
        w=1.0
        for t in range(a,l): w*=(p-dk[t])/p
        s+=w
    return s
def E(k,detail=False):
    P=primes(k); best=(-1e9,0); tot=0
    for i in range(k):
        lg=0
        for p in P:
            s=sfac(p,k,i)
            if s<=0: lg=None;break
            lg+=math.log(s)
        if lg is None: continue
        tot+=math.exp(lg)
        if lg>best[0]: best=(lg,i)
    return tot,best
for k in map(int,sys.argv[1:]):
    tot,(lg,i)=E(k)
    P=primes(k)
    bands=[(1,k**.5),(k**.5,k/3),(k/3,k/2),(k/2,k)]
    c=[sum(math.log(sfac(p,k,i)) for p in P if a<p<=b) for a,b in bands]
    print(k,'E=%.3g'%tot,'best i=%d share=%.2f'%(i,math.exp(lg)/tot),'bands(<=sqrt,..k/3,..k/2,..k)=',['%.2f'%x for x in c])
