// Erdős 680 / 681, segmented exhaustive search.
// 680: n is good iff some k>=1 has lpf(n+k) > k^2+1.
// 681: n is good iff some k>=1 has n+k composite and lpf(n+k) > k^2.
// usage: ./seg680 LO HI [KMAX]   (checks LO <= n < HI); prints bad n for 680, histogram of the least good k (680),
// record least k, and for 681 the number of bad n per run plus the count of n with n+1 prime.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <omp.h>
static int KMAX=3000;
#define SEG (1<<19)
int main(int c,char**v){
  int64_t LO=atoll(v[1]), HI=atoll(v[2]); if(c>3) KMAX=atoi(v[3]);
  int64_t R=(int64_t)sqrt((double)(HI+KMAX))+2;
  char *comp=calloc(R+1,1); int np=0; uint32_t *pr=malloc(sizeof(uint32_t)*(R/2+10));
  for(int64_t i=2;i<=R;i++){ if(!comp[i]){ if(i>=5) pr[np++]=i; for(int64_t j=i*i;j<=R;j+=i) comp[j]=1; } }
  int64_t nseg=(HI-LO+SEG-1)/SEG;
  int64_t *hist=calloc(KMAX+1,8);
  int64_t bad680=0,bad681=0,npr=0,last681=0; int64_t reck=0,recn=0, reck1=0,recn1=0;
  #pragma omp parallel
  {
    uint32_t *lp=malloc(sizeof(uint32_t)*(SEG+KMAX+1));
    int64_t *h=calloc(KMAX+1,8);
    int64_t b680=0,b681=0,pc=0,l681=0,rk=0,rn=0,rk1=0,rn1=0;
    #pragma omp for schedule(dynamic,4)
    for(int64_t s=0;s<nseg;s++){
      int64_t a=LO+s*(int64_t)SEG, b=a+SEG; if(b>HI) b=HI;
      int64_t len=b-a+KMAX+1;            // lp[i] is lpf of a+i (0 = prime above R, or m<2)
      memset(lp,0,sizeof(uint32_t)*len);
      for(int i=np-1;i>=0;i--){ int64_t p=pr[i]; int64_t st=((a+p-1)/p)*p; if(st<p*p) st=p*p;
        for(int64_t m=st-a;m<len;m+=p) lp[m]=p; }
      for(int64_t i=0;i<len;i++){ int64_t m=a+i; if(m%2==0){ if(m>2) lp[i]=2; else if(m==2) lp[i]=0; } else if(m%3==0 && m>3) lp[i]=3; }
      // small m: lp from table is fine because st>=p*p leaves primes at 0
      for(int64_t n=a;n<b;n++){
        int64_t i0=n-a, f=0;
        for(int64_t k=1;k<=KMAX && k*k+1<n+k;k++){ uint32_t l=lp[i0+k]; int64_t m=n+k; int64_t lf = l? l : m; if(m<2) lf=0; if(lf>k*k+1){f=k;break;} }
        if(!f){ int64_t lim=0; while((lim+1)*(lim+1)+1<n+lim+1) lim++; if(lim>KMAX){ fprintf(stderr,"KMAX hit at n=%lld\n",(long long)n); }
                b680++;
                #pragma omp critical
                printf("bad680 %lld\n",(long long)n); }
        else { h[f]++; if(f>rk||(f==rk&&n<rn)){rk=f;rn=n;} }
        // 681
        if(lp[i0+1]==0 && n+1>=2){ pc++;
          f=0;
          for(int64_t k=3;k<=KMAX && k*k*k*k<n+k;k+=2){ uint32_t l=lp[i0+k]; if(l && (int64_t)l>k*k){f=k;break;} }
          if(!f){ b681++; if(n>l681) l681=n; } else if(f>rk1){rk1=f;rn1=n;}
        }
      }
    }
    #pragma omp critical
    { for(int k=0;k<=KMAX;k++) hist[k]+=h[k]; bad680+=b680; bad681+=b681; npr+=pc; if(l681>last681) last681=l681;
      if(rk>reck||(rk==reck&&rn<recn)){reck=rk;recn=rn;} if(rk1>reck1){reck1=rk1;recn1=rn1;} }
    free(lp);
  }
  printf("range [%lld,%lld): bad680 %lld; max least k %lld at n=%lld\n",(long long)LO,(long long)HI,(long long)bad680,(long long)reck,(long long)recn);
  printf("681: n with n+1 prime %lld, of these bad %lld (largest %lld); max least k among good %lld at n=%lld\n",(long long)npr,(long long)bad681,(long long)last681,(long long)reck1,(long long)recn1);
  printf("hist"); for(int k=1;k<=KMAX;k++) if(hist[k]) printf(" %d:%lld",k,(long long)hist[k]); printf("\n");
}
