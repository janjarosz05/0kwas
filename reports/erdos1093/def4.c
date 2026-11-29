// Erdős 1093/1094: all pairs (n,k), n >= 2k, with defined deficiency >= 1, over ALL n, for one k.  Wide-integer version.
// Same search as def2.c (Lemma A: smooth term m | L_k; Lemma B: exponent bounds per i), but the divisors m are walked
// by a depth-first product and only the residues of m modulo the first T test moduli p^L are carried along; a candidate
// that passes those T clocks is rebuilt as a 256-bit integer and tested fully.
// usage: ./def4 k   prints "k n deficiency" once per pair, then "DONE k pairs tests".
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef unsigned _BitInt(256) big;
#define T 5
static int k, np, pr[200], ex[200], ord[200];
static int nq, q[200], am[200], ecur[200], cur_i;
static unsigned tm[T], tp[T]; static int nt;
static long long found=0; static double tests=0;
static void pu(big x){ char b[128]; int l=0; if(!x) b[l++]='0'; while(x){ b[l++]='0'+(int)(x%10); x/=10; } while(l) putchar(b[--l]); }
static int passes_big(big n,int p){ int kk=k; while(kk){ if(kk%p>(int)(n%p)) return 0; n/=p; kk/=p; } return 1; }
static int admissible(big n){ for(int j=0;j<np;j++) if(!passes_big(n,ord[j])) return 0; return 1; }
static int smooth(big m){ if(m==0) return 0; for(int j=0;j<np;j++){ int p=pr[j]; while(m%p==0) m/=p; } return m==1; }
static inline int passes_small(unsigned r,int p){ int kk=k; while(kk){ if((unsigned)(kk%p)>r%p) return 0; r/=p; kk/=p; } return 1; }
static void leaf(const unsigned *R,double lg){
  tests+=1;
  for(int j=0;j<nt;j++){ unsigned r=(R[j]+cur_i)%tm[j]; if(!passes_small(r,tp[j])) return; }
  big m=1; for(int z=0;z<nq;z++) for(int t=0;t<ecur[z];t++) m*=q[z];
  big n=m+cur_i; if(n<(big)(2*k)) return; if(!admissible(n)) return;
  for(int i2=0;i2<cur_i;i2++) if(smooth(n-i2)) return;
  int d=0; for(int i2=0;i2<k;i2++) if(smooth(n-i2)) d++;
  printf("%d ",k); pu(n); printf(" %d\n",d); fflush(stdout); found++;
}
static void rec(int z,const unsigned *R,double lg){
  if(z==nq){ leaf(R,lg); return; }
  unsigned S[T]; for(int j=0;j<nt;j++) S[j]=R[j];
  for(int e=0;e<=am[z];e++){ ecur[z]=e; rec(z+1,S,lg);
    for(int j=0;j<nt;j++) S[j]=(unsigned)(((unsigned long long)S[j]*q[z])%tm[j]); }
}
int main(int c,char**v){
  k=atoi(v[1]);
  np=0; for(int p=2;p<=k;p++){ int pq=1; for(int d=2;d*d<=p;d++) if(p%d==0) pq=0; if(pq){ pr[np]=p; int e=0; long long t=p; while(t<=k){e++;t*=p;} ex[np]=e; np++; } }
  int no=0; for(int j=0;j<np;j++) if(2*pr[j]>k) ord[no++]=pr[j]; for(int j=np-1;j>=0;j--) if(2*pr[j]<=k) ord[no++]=pr[j];
  nt=np<T?np:T; for(int j=0;j<nt;j++){ int p=ord[j]; unsigned M=p; while(M<=(unsigned)k) M*=p; tm[j]=M; tp[j]=p; }
  for(int i=0;i<k;i++){
    nq=0; double lg=0;
    for(int j=0;j<np;j++){ int p=pr[j],a=0,kk=k,ii=i; while(a<ex[j] && ii%p>=kk%p){a++;ii/=p;kk/=p;} if(a){ q[nq]=p; am[nq]=a; lg+=a*log2((double)p); nq++; } }
    if(lg>250){ printf("OVERFLOW %d %d\n",k,i); continue; }
    cur_i=i; unsigned R[T]; for(int j=0;j<nt;j++) R[j]=1%tm[j];
    rec(0,R,0);
  }
  printf("DONE %d %lld %.3g\n",k,found,tests);
}
