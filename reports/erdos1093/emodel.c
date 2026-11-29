// E(k) of model1093.py in C: expected number of pairs (n,k) with defined deficiency >= 1 under the clock model.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <omp.h>
int main(int c,char**v){ int K1=atoi(v[1]),K2=atoi(v[2]),B=atoi(v[3]);
  double blk=0; 
  for(int k=K1;k<=K2;k++){
    int np=0; static int pr[2000],L[2000]; 
    for(int p=2;p<=k;p++){ int q=1; for(int d=2;d*d<=p;d++) if(p%d==0){q=0;break;} if(q){ pr[np]=p; int l=1; long long t=p; while(t<=k){l++;t*=p;} L[np]=l; np++; } }
    double tot=0;
    #pragma omp parallel for reduction(+:tot) schedule(static)
    for(int i=0;i<k;i++){ double lg=0; int zero=0;
      for(int j=0;j<np && !zero;j++){ int p=pr[j],l=L[j]; int dk[20],di[20]; int kk=k,ii=i; for(int t=0;t<l;t++){dk[t]=kk%p;kk/=p;di[t]=ii%p;ii/=p;}
        double s=0; int ok=1; for(int a=0;a<l;a++){ if(a>0 && di[a-1]<dk[a-1]) ok=0; if(!ok) break; double w=1; for(int t=a;t<l;t++) w*=(double)(p-dk[t])/p; s+=w; }
        if(s<=0) zero=1; else lg+=log(s); }
      if(!zero) tot+=exp(lg); }
    blk+=tot; if(k%B==0||k==K2){ printf("k<=%d block sum %.4g (last E(k)=%.3g)\n",k,blk,tot); blk=0; }
  } }
