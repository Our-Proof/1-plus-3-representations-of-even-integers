/* A3 independent check of the reciprocal-prime cap 2/S^2 used by VPS99 below S=246.
   Sieve all primes up to XMAX=4e10 (segmented, odd-only, OpenMP <=4 threads) and compute
     R(x) = sum_{9e8<p<=x} 1/p - (loglog x - loglog 9e8)   on [9e8, 4e10]   (max/min -> oscillation on every suffix)
     E(x) = theta(x) - x                                    (bounds of E/sqrt(x) on [9e8,4e10], cf. Buthe: -1.95<E/sqrt x<0)
   Build: gcc -O2 -march=native -fopenmp a3_recip.c -o a3_recip.exe -lm ;  Run: ./a3_recip.exe > logs/a3_recip.log
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <omp.h>
#define SPAN 10000000LL      /* integers per segment */
#define HALF (SPAN/2)
int main(void){
    const long long XMAX=40000000000LL, X0=900000000LL;
    const int NSEG=(int)(XMAX/SPAN), S0=(int)(X0/SPAN);
    int lim=200001; char *c=calloc(lim+1,1); int *bp=malloc(sizeof(int)*20000); int nb=0;
    for(int i=2;i<=lim;i++){ if(!c[i]){ if(i>2) bp[nb++]=i; for(long long j=(long long)i*i;j<=lim;j+=i) c[j]=1; } }
    long double *th=calloc(NSEG,sizeof(long double)), *thmax=calloc(NSEG,sizeof(long double)), *thmin=calloc(NSEG,sizeof(long double));
    long double *rs=calloc(NSEG,sizeof(long double)), *rmax=calloc(NSEG,sizeof(long double)), *rmin=calloc(NSEG,sizeof(long double));
    long long *cnt=calloc(NSEG,sizeof(long long));
    #pragma omp parallel for schedule(dynamic,4) num_threads(4)
    for(int k=0;k<NSEG;k++){
        unsigned char *sv=malloc(HALF); memset(sv,1,HALF);
        long long lo=(long long)k*SPAN;            /* odd numbers lo+1, lo+3, ..., index i <-> lo+2i+1 */
        for(int t=0;t<nb;t++){ long long p=bp[t]; if(p*p>lo+SPAN) break;
            long long st=p*p; if(st<lo+1){ st=((lo+1+p-1)/p)*p; if((st&1)==0) st+=p; }
            for(long long j=(st-lo-1)/2;j<HALF;j+=p) sv[j]=0; }
        if(k==0) sv[0]=0; /* 1 is not prime */
        long double t_loc=0, tmx=-1e30L, tmn=1e30L, s=0, mx=0, mn=0; long long n=0;
        long double LL0 = (k>=S0)? logl(logl((long double)lo)) : 0;
        if(k==0){ t_loc=logl(2.0L); n=1; } /* prime 2 */
        for(long long i=0;i<HALF;i++) if(sv[i]){
            long long p=lo+2*i+1; long double lp=logl((long double)p);
            long double pre=t_loc-(long double)(p-lo); if(pre<tmn) tmn=pre;
            t_loc+=lp; long double post=t_loc-(long double)(p-lo); if(post>tmx) tmx=post; n++;
            if(k>=S0){ long double d=logl(lp)-LL0; long double a=s-d; if(a<mn) mn=a; s+=1.0L/(long double)p; a=s-d; if(a>mx) mx=a; }
        }
        { long double e=t_loc-(long double)SPAN; if(e<tmn) tmn=e; if(e>tmx) tmx=e; }
        if(k>=S0){ long double d=logl(logl((long double)(lo+SPAN)))-LL0; long double a=s-d; if(a<mn) mn=a; rs[k]=a; rmax[k]=mx; rmin[k]=mn; }
        th[k]=t_loc-(long double)SPAN; thmax[k]=tmx; thmin[k]=tmn; cnt[k]=n; free(sv);
    }
    long long pi=0; long double G=0; /* G = theta(x_k)-x_k */
    long double emax=-1e30L, emin=1e30L;
    for(int k=0;k<NSEG;k++){
        if(k>=S0){ long double xl=(long double)k*SPAN, xr=xl+SPAN;
            long double lo_v=(G+thmin[k]), hi_v=(G+thmax[k]);
            long double a=lo_v/sqrtl(lo_v<0?xl:xr), b=hi_v/sqrtl(hi_v<0?xr:xl);
            if(a<emin) emin=a; if(b>emax) emax=b; }
        G+=th[k]; pi+=cnt[k];
        if(k==S0-1) printf("pi(9e8)=%lld theta(9e8)-9e8=%.6Lf\n",pi,G);
    }
    printf("pi(4e10)=%lld  theta(4e10)-4e10=%.6Lf\n",pi,G);
    printf("on [9e8,4e10]: %.6Lf <= (theta(x)-x)/sqrt(x) <= %.6Lf   (segment-conservative enclosure)\n",emin,emax);
    /* suffix oscillation of R on [x_k, 4e10]: scan from the right */
    long double *osc=calloc(NSEG+1,sizeof(long double));
    { /* F_k = sum_{j<k} rs[j]; values on segment k lie in [F_k+rmin_k, F_k+rmax_k] */
      long double *F=calloc(NSEG+1,sizeof(long double)); for(int k=S0;k<NSEG;k++) F[k+1]=F[k]+rs[k];
      long double M=-1e30L, m=1e30L;
      for(int k=NSEG-1;k>=S0;k--){ if(F[k]+rmax[k]>M) M=F[k]+rmax[k]; if(F[k]+rmin[k]<m) m=F[k]+rmin[k]; osc[k]=M-m; }
      printf("R(4e10)-R(9e8) = %.12Le ; osc on [9e8,4e10] = %.6Le\n",F[NSEG],osc[S0]);
    }
    const long double PI8=8*3.14159265358979323846L; long double lB=logl((long double)XMAX);
    long double Dtail=(3*lB+6)*expl(-lB/2)/PI8;
    printf("Schoenfeld finite-interval cap beyond 4e10: D(log 4e10)=%.6Le\n",Dtail);
    printf("  S   x=e^{.093S}   osc[seg(x),4e10]   osc+Dtail     2/S^2      (osc+Dtail)*S^2   Schoenfeld-only D(.093S)*S^2\n");
    for(int S=222;S<=250;S++){ long double l=0.093L*S, x=expl(l); int k=(int)(x/SPAN); if(k>=NSEG) { printf("%3d beyond range\n",S); continue; }
        long double o=osc[k]; long double D=(3*l+6)*expl(-l/2)/PI8;
        printf("%3d  %.4Le  %.6Le  %.6Le  %.6Le  %.4Lf   %.4Lf\n",S,x,o,o+Dtail,2.0L/((long double)S*S),(o+Dtail)*S*S,D*S*S); }
    return 0;
}
