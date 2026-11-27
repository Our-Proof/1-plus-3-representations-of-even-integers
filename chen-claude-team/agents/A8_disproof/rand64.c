// rand64.c -- A8_disproof: random even N in [1e19, 1.8e19): pmin(N) and w(N), fully deterministic arithmetic.
//   pmin(N) = least prime p with Omega(N-p) <= 2 ;  w(N) = least m in P2 with N-m prime.
// Primality: deterministic Miller-Rabin for n < 2^64 (bases 2..37).  Omega(n)<=2 for composite odd n:
//   trial division by all primes <= n^(1/3): smallest factor f found -> Omega<=2 iff n/f prime; none found -> exactly 2 factors.
// Build: gcc -O2 -march=native -fopenmp rand64.c -o rand64.exe -lm
// Run:   rand64.exe NSAMPLES [seed]   -> rand64_out.txt
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <omp.h>
typedef uint64_t u64; typedef unsigned __int128 u128; typedef uint32_t u32;
static inline u64 mulmod(u64 a,u64 b,u64 n){ return (u64)((u128)a*b%n); }
static u64 powmod(u64 a,u64 e,u64 n){ u64 r=1; a%=n; while(e){ if(e&1) r=mulmod(r,a,n); a=mulmod(a,a,n); e>>=1; } return r; }
static int isprime64(u64 n){
  static const u64 B[12]={2,3,5,7,11,13,17,19,23,29,31,37};
  if(n<2) return 0; for(int i=0;i<12;i++){ if(n%B[i]==0) return n==B[i]; }
  u64 d=n-1; int s=0; while(!(d&1)){ d>>=1; s++; }
  for(int i=0;i<12;i++){ u64 x=powmod(B[i],d,n); if(x==1||x==n-1) continue; int ok=0;
    for(int r=1;r<s;r++){ x=mulmod(x,x,n); if(x==n-1){ ok=1; break; } } if(!ok) return 0; }
  return 1;
}
#define PL 2700000
static u32 *pr; static int npr; static u32 *ap; static int nap;
static int omega_le2(u64 n){ // n odd >= 3
  if(isprime64(n)) return 1;
  for(int i=1;i<npr;i++){ u64 p=pr[i]; if(p*p*p>n) return 1; if(n%p==0) return isprime64(n/p); }
  return 1;
}
static u64 splitmix(u64 x){ x+=0x9E3779B97F4A7C15ULL; x=(x^(x>>30))*0xBF58476D1CE4E5B9ULL; x=(x^(x>>27))*0x94D049BB133111EBULL; return x^(x>>31); }
int main(int argc,char**argv){
  long long NS = argc>1?atoll(argv[1]):100000; u64 seed=argc>2?strtoull(argv[2],0,10):20261126ULL;
  char *sv=calloc(PL+1,1); pr=malloc(sizeof(u32)*250000); npr=0;
  for(u64 i=2;i<=PL;i++){ if(!sv[i]){ pr[npr++]=(u32)i; for(u64 j=i*i;j<=PL;j+=i) sv[j]=1; } }
  // odd P2 anchors up to 100000
  ap=malloc(sizeof(u32)*60000); nap=0;
  for(u32 m=3;m<=100000;m+=2){ if(!sv[m]){ ap[nap++]=m; continue; } u32 f=0; for(int i=1;;i++){ if(m%pr[i]==0){ f=pr[i]; break; } } if(!sv[m/f]) ap[nap++]=m; }
  #define HP 2000
  #define HW 6000
  static u64 hp[8][HP], hw[8][HW]; static u64 mxp[8],mxpN[8],mxw[8],mxwN[8]; static double sp[8],sw[8];
  double t0=omp_get_wtime();
  #pragma omp parallel for schedule(dynamic,256) num_threads(6)
  for(long long i=0;i<NS;i++){
    int t=omp_get_thread_num();
    u64 N=10000000000000000000ULL + 2*(splitmix(seed+(u64)i)%4000000000000000000ULL);
    u64 pm=0;
    if(isprime64((N-2)/2)) pm=2;
    else for(int k=1;k<npr;k++){ if(omega_le2(N-pr[k])){ pm=pr[k]; break; } }
    u64 w=0; for(int k=0;k<nap;k++){ if(isprime64(N-ap[k])){ w=ap[k]; break; } }
    if(pm==0||w==0){
      #pragma omp critical
      printf("NO REPRESENTATION FOUND WITHIN LIMITS: N=%llu pm=%llu w=%llu\n",(unsigned long long)N,(unsigned long long)pm,(unsigned long long)w);
    }
    hp[t][pm<HP?pm:HP-1]++; hw[t][w<HW?w:HW-1]++; sp[t]+=pm; sw[t]+=w;
    if(pm>mxp[t]){ mxp[t]=pm; mxpN[t]=N; } if(w>mxw[t]){ mxw[t]=w; mxwN[t]=N; }
  }
  double el=omp_get_wtime()-t0;
  u64 MP=0,MPN=0,MW=0,MWN=0; double SP=0,SW=0;
  for(int t=0;t<8;t++){ if(mxp[t]>MP){ MP=mxp[t]; MPN=mxpN[t]; } if(mxw[t]>MW){ MW=mxw[t]; MWN=mxwN[t]; } SP+=sp[t]; SW+=sw[t]; }
  FILE*f=fopen("rand64_out.txt","w");
  fprintf(f,"# samples %lld seed %llu  N uniform even in [1e19,1.8e19)  time %.1fs\n",NS,(unsigned long long)seed,el);
  fprintf(f,"# mean pmin %.4f  max pmin %llu at N=%llu\n# mean w %.4f  max w %llu at N=%llu\n",SP/NS,(unsigned long long)MP,(unsigned long long)MPN,SW/NS,(unsigned long long)MW,(unsigned long long)MWN);
  fprintf(f,"# histogram: value count_pmin count_w\n");
  for(int v=0;v<HW;v++){ u64 a=0,b=0; for(int t=0;t<8;t++){ if(v<HP) a+=hp[t][v]; b+=hw[t][v]; } if(a|b) fprintf(f,"%d %llu %llu\n",v,(unsigned long long)a,(unsigned long long)b); }
  fclose(f);
  fprintf(stderr,"done %.1fs: mean pmin %.4f max pmin %llu (N=%llu); mean w %.4f max w %llu (N=%llu)\n",el,SP/NS,(unsigned long long)MP,(unsigned long long)MPN,SW/NS,(unsigned long long)MW,(unsigned long long)MWN);
  return 0;
}
