import math, sys
sys.argv=['x']
exec(open('model680.py').read().split('if __name__')[0])
def expect(lo,hi,m=13):
    g=np.geomspace(lo,hi,m); f=np.array([pbad681(x)*x/math.log(x) for x in g]); lg=np.log(g)
    return float(np.sum(0.5*(f[1:]+f[:-1])*np.diff(lg)))
print("expected number of bad n for 681 (model) by range")
print(" [1e8,1e11): model %.4g, observed 6826249"%(expect(1e8,1e9)+expect(1e9,1e10)+expect(1e10,1e11)))
for e in range(11,16):
    for a,b in [(1,2),(2,5),(5,10)]:
        print(f" [{a}e{e},{b}e{e}): {expect(a*10**e,b*10**e,7):.4g}")
print(" window [1e12,1e12+1e9): model %.1f observed 118"%(pbad681(1e12)*36190991))
print(" window [1e13,1e13+2e9): model %.2f observed 0"%(pbad681(1e13)*66815381))
