/* Independent check of the "all sub-interval" Euler-product condition
   prod_{u<=p<v, p>T} (1-1/(p-1))^{-1} < (1+eps) log v/log u   for T<=u<v<=S.
   Computes  maxdrop = max_{k<=j} [loglog p_k - C(<p_k)] - [loglog p_j - C(<=p_j)]
   with C = sum log(1+1/(p-2)) over T<p, plus the u=T start, in 80-bit long double.
   usage: prodcert T S                                       (A2_tail_base audit) */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
int main(int argc,char**argv){
    long T=atol(argv[1]), S=atol(argv[2]);
    char *sv=malloc(S+1); memset(sv,1,S+1); sv[0]=sv[1]=0;
    for(long i=2;i*i<=S;i++) if(sv[i]) for(long j=i*i;j<=S;j+=i) sv[j]=0;
    long double cum=0, peak=logl(logl((long double)T)), maxdrop=0; long cnt=0, pk=T, bestu=T, bestv=T;
    long double comp=0; /* Kahan */
    for(long p=T+1;p<=S;p++) if(sv[p]){
        long double ll=logl(logl((long double)p));
        long double before=ll-cum;
        if(before>peak){peak=before; pk=p;}
        long double term=log1pl(1.0L/(long double)(p-2));
        long double y=term-comp, t=cum+y; comp=(t-cum)-y; cum=t;
        long double after=ll-cum;
        if(peak-after>maxdrop){maxdrop=peak-after; bestu=pk; bestv=p;}
        cnt++;
    }
    printf("T=%ld S=%ld primes=%ld\n",T,S,cnt);
    printf("max log-excess on [T,S] = %.18Lf  (u=%ld, v just above %ld)\n",maxdrop,bestu,bestv);
    printf("implied minimal 1/eps = %.3Lf\n",1.0L/expm1l(maxdrop));
    /* tail: v>S.  E(v)<=2/(sqrt(v)log v) (BJS L16, v<=1e12); RH/Schoenfeld beyond; -E(u)<=2.964e-6/log T; Euler-log excess 2/(T-2) */
    long double tail=2.0L/(sqrtl((long double)S)*logl((long double)S))+2.964e-6L/logl((long double)T)+2.0L/(T-2);
    printf("tail bound (v>S)        = %.18Lf\n",tail);
    return 0;
}
