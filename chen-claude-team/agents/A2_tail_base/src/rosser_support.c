/* Independent count of the support of the Rosser (beta=2) UPPER sieve weights on primes p0<=p<=T
   at level D0=T^(u16/16):  #{ d = p1>...>pn : p1...pm*pm^2 < D0 for all odd m<=n }  (includes d=1).
   mode 0: nearest log labels (estimate); mode 1: floor labels, "may pass" rule B+3b<J (upper bound
   up to double rounding).  usage: rosser_support T p0 u16 scale mode      (A2_tail_base audit) */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
int main(int argc,char**argv){
    long T=atol(argv[1]); long p0=atol(argv[2]); int u16=atoi(argv[3]); int scale=atoi(argv[4]); int mode=atoi(argv[5]);
    char *sv=malloc(T+1); memset(sv,1,T+1); sv[0]=sv[1]=0;
    for(long i=2;i*i<=T;i++) if(sv[i]) for(long j=i*i;j<=T;j+=i) sv[j]=0;
    double h=log(2.0)/scale, logD=u16/16.0*log((double)T), Jr=logD/h; long J=(long)ceil(Jr);
    double *X0=calloc(J+1,sizeof(double)), *X1=calloc(J+1,sizeof(double)); X0[0]=1.0; long top=0;
    for(long p=T;p>=p0;p--) if(sv[p]){
        double lp=log((double)p)/h; long b=(mode==0)?(long)floor(lp+0.5):(long)floor(lp);
        long c=(mode==0)?(long)ceil(Jr-3.0*b):J-3*b; if(c<0)c=0;
        long ntop=top+b; if(ntop>J-1) ntop=J-1;
        for(long B=ntop;B>=0;B--){ long Bs=B-b; if(Bs>=0&&Bs<=top){ double from1=X1[Bs], from0=(Bs<c)?X0[Bs]:0.0; X0[B]+=from1; X1[B]+=from0; } }
        top=ntop;
    }
    double tot=0; for(long B=0;B<=top;B++) tot+=X0[B]+X1[B];
    printf("T=%ld p0=%ld u=%d/16 scale=%d mode=%d J=%ld : upper-sieve support count = %.6e\n",T,p0,u16,scale,mode,J,tot);
    return 0;
}
