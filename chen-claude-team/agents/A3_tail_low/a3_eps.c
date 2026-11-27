/* A3 independent check of the VPS99 "epsilon product" premise used by the low-segment Rosser large layer:
     for all T <= u < w :  prod_{u<=p<w} (1-g(p))^{-1} <= (1+EPS(T)) * log w / log u ,   g(p)=1/(p-1), p odd prime
   with EPS(1500000)=.000047127, EPS(750000)=.000080385, EPS(500000)=.000168195 (values hard-coded in their scripts).
   Q(x) = sum_{2<p<x} log((p-1)/(p-2)) - loglog x ;  need  sup_{T<=u<w} Q(w)-Q(u) <= log(1+EPS).
   Direct sieve to XMAX=4e10; beyond it use Lee-Nosal Cor.1.3 (RH): |e^gamma log x prod_{p<=x}(1-1/p) - 1| <= 3 log x/(8 pi sqrt x).
   Build: gcc -O2 -march=native -fopenmp -D__USE_MINGW_ANSI_STDIO=1 a3_eps.c -o a3_eps.exe -lm ; Run: ./a3_eps.exe > logs/a3_eps.log */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <omp.h>
#define SPAN 250000LL
#define HALF (SPAN/2)
int main(void){
    const long long XMAX=40000000000LL; const int NSEG=(int)(XMAX/SPAN);
    int lim=200001; char *c=calloc(lim+1,1); int *bp=malloc(sizeof(int)*20000); int nb=0;
    for(int i=2;i<=lim;i++){ if(!c[i]){ if(i>2) bp[nb++]=i; for(long long j=(long long)i*i;j<=lim;j+=i) c[j]=1; } }
    long double *sum=calloc(NSEG,sizeof(long double)),*minpre=calloc(NSEG,sizeof(long double)),*maxpost=calloc(NSEG,sizeof(long double)),*dd=calloc(NSEG,sizeof(long double));
    #pragma omp parallel for schedule(dynamic,64) num_threads(4)
    for(int k=0;k<NSEG;k++){
        unsigned char sv[HALF]; memset(sv,1,HALF);
        long long lo=(long long)k*SPAN;
        for(int t=0;t<nb;t++){ long long p=bp[t]; if(p*p>lo+SPAN) break;
            long long st=p*p; if(st<lo+1){ st=((lo+1+p-1)/p)*p; if((st&1)==0) st+=p; }
            for(long long j=(st-lo-1)/2;j<HALF;j+=p) sv[j]=0; }
        if(k==0) sv[0]=0;
        long double s=0, mn=1e30L, mx=-1e30L, d=-1e30L;
        if(k>=1){ mn = -logl(logl((long double)lo)); }   /* u = lo (segment start), Q(lo)-F_k */
        for(long long i=0;i<HALF;i++) if(sv[i]){
            long long p=lo+2*i+1; long double ll = (k>=1)? logl(logl((long double)p)) : 0;
            long double pre=s-ll; if(k>=1 && pre<mn) mn=pre;
            s+=log1pl(1.0L/(long double)(p-2));
            long double post=s-ll; if(k>=1){ if(post>mx) mx=post; if(post-mn>d) d=post-mn; }
        }
        sum[k]=s; minpre[k]=mn; maxpost[k]=mx; dd[k]=d;
    }
    const long double GAM=0.57721566490153286061L, TWOC2=1.32032363169373914785L, PI8=8*3.14159265358979323846L;
    long double Qinf=GAM-logl(TWOC2); long double lB=logl((long double)XMAX); long double tail=3*lB/(PI8*sqrtl((long double)XMAX))+1e-9L;
    long double *F=calloc(NSEG+1,sizeof(long double)); for(int k=0;k<NSEG;k++) F[k+1]=F[k]+sum[k];
    printf("Q_inf=gamma-log(2C2)=%.12Lf ; Q(4e10)=%.12Lf ; Lee-Nosal tail bound at 4e10 = %.4Le\n",Qinf,F[NSEG]-logl(lB),tail);
    long long Ts[3]={1500000,750000,500000}; long double EPS[3]={0.000047127L,0.000080385L,0.000168195L};
    for(int j=0;j<3;j++){
        int k0=(int)(Ts[j]/SPAN); long double m=1e30L, best=-1e30L, gmin=1e30L; long long where=0;
        for(int k=k0;k<NSEG;k++){
            long double cand=dd[k]; if(F[k]+maxpost[k]-m>cand) cand=F[k]+maxpost[k]-m;
            if(cand>best){ best=cand; where=(long long)k*SPAN; }
            if(F[k]+minpre[k]<m) m=F[k]+minpre[k];
        }
        gmin=m;
        long double a=best, b=Qinf-gmin+tail, cc=2*tail; long double need=a; if(b>need) need=b; if(cc>need) need=cc;
        printf("T=%lld: sup_{T<=u<w<=4e10}[Q(w)-Q(u)]=%.6Le (near w~%lld) ; Qinf-minQ+tail=%.6Le ; 2*tail=%.6Le\n",Ts[j],a,where,b,cc);
        printf("   => required eps >= exp(max)-1 = %.6Le ; VPS99 EPS=%.6Le ; %s (ratio %.4Lf)\n",expm1l(need),EPS[j],(expm1l(need)<=EPS[j])?"OK":"VIOLATED",expm1l(need)/EPS[j]);
    }
    return 0;
}
