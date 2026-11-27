/* Independent floating-point evaluation of the Rosser (beta=2) "first failure" masses
     eta_+ = sum_{n odd} T_n / V ,  eta_- = sum_{n even} T_n / V
   for the sieve by primes p0 <= p <= T, g(p)=1/(p-1), level D0 = T^(u16/16).
   mode 0: "nearest" labels (plain estimate);  mode 1: floor labels with the project's
   conservative pass/fail rule (upper bound up to double rounding).
   usage: rosser_eta T p0 u16 scale mode                       (A2_tail_base audit) */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
int main(int argc,char**argv){
    long T=atol(argv[1]); long p0=atol(argv[2]); int u16=atoi(argv[3]); int scale=atoi(argv[4]); int mode=atoi(argv[5]);
    char *sv=malloc(T+1); memset(sv,1,T+1); sv[0]=sv[1]=0;
    for(long i=2;i*i<=T;i++) if(sv[i]) for(long j=i*i;j<=T;j+=i) sv[j]=0;
    double h=log(2.0)/scale, logD=u16/16.0*log((double)T);
    double Jr=logD/h; long J=(long)ceil(Jr);
    /* K = max number of smallest primes with product < D0 */
    int K=0; {double s=0; for(long p=p0;p<=T;p++) if(sv[p]){ s+=log((double)p); if(s>=logD) break; K++; }}
    for(int checked=1;checked>=0;checked--){   /* checked=1: odd lengths tested (upper), 0: even (lower) */
        double *X0=calloc(J+1,sizeof(double)), *X1=calloc(J+1,sizeof(double));
        X0[0]=1.0; long top=0; double fail=0;
        for(long p=T;p>=p0;p--) if(sv[p]){
            double t=1.0/(double)(p-2), lp=log((double)p)/h;
            long b=(mode==0)? (long)floor(lp+0.5) : (long)floor(lp);
            long c,f;   /* sources B<c may pass; sources B>=f may fail */
            if(mode==0){ c=(long)ceil(Jr-3.0*b); if(c<0)c=0; f=c; }
            else{
                c=J-3*b; if(c<0)c=0;
                f=J-3*(b+1)-K+1; if(f<0)f=0;
                while(f<J){ long k=f/b; if(k>K-1)k=K-1; if(f+k+3*(b+1)<J) f++; else break; }
            }
            /* failure mass from sources of parity (1-checked) */
            double *src=(checked==1)?X0:X1;   /* new length parity = checked */
            double sfail=0; for(long B=f;B<=top;B++) sfail+=src[B];
            fail+=t*sfail;
            long ntop=top+b; if(ntop>J-1) ntop=J-1;
            for(long B=ntop;B>=0;B--){
                double a0=0,a1=0;
                long Bs=B-b;
                if(Bs>=0 && Bs<=top){
                    /* into parity 0 from X1 ; into parity 1 from X0 */
                    double from1=X1[Bs], from0=X0[Bs];
                    if(checked==0){ if(Bs>=c) from1=0; }   /* new parity 0 is checked */
                    else          { if(Bs>=c) from0=0; }   /* new parity 1 is checked */
                    a0=t*from1; a1=t*from0;
                }
                X0[B]=(1+t)*X0[B]+a0; X1[B]=(1+t)*X1[B]+a1;
            }
            top=ntop;
        }
        printf("T=%ld p0=%ld u=%d/16 scale=%d mode=%d J=%ld K=%d  %s eta = %.12e\n",T,p0,u16,scale,mode,J,K,checked?"upper(+)":"lower(-)",fail);
        free(X0);free(X1);
    }
    return 0;
}
