// exh.c -- A8_disproof: exhaustive statistics for all even N in [4, X].
//   g(N)    = least prime p with N-p prime            (binary Goldbach least prime)
//   pmin(N) = least prime p with N-p in P2, N-p>=2    (P2 = primes and semiprimes, Omega<=2)
//   w(N)    = least m in P2 (m>=2) with N-m prime
// Also: exact representation counts R1(N)=#{p<N prime: N-p prime}, R2(N)=#{p<N prime: Omega(N-p)=2}.
// Build: gcc -O2 -march=native -fopenmp exh.c -o exh.exe -lm
// Run:   exh.exe X [N1 N2 ...]      (X = sieve limit; N_i <= X get exact R1,R2 counts)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <omp.h>
typedef uint64_t u64; typedef uint32_t u32;
static u64 *PB, *SB; // odd-number bitmaps: bit i <-> n=2i+1.  PB: prime, SB: Omega(n)<=2 (n>=3)
#define GET(B,i) (((B)[(i)>>6]>>((i)&63))&1ULL)
#define SETB(B,i) ((B)[(i)>>6]|=1ULL<<((i)&63))
#define CLR(B,i) ((B)[(i)>>6]&=~(1ULL<<((i)&63)))
static inline int isprime(u64 n){ if(n<2) return 0; if(n==2) return 1; if(!(n&1)) return 0; return (int)GET(PB,n>>1); }
static inline int isP2(u64 n){ if(n<2) return 0; if(n&1) return (int)GET(SB,n>>1); if(n==2||n==4) return 1; return isprime(n>>1); }
static u32 *pr; static int npr;       // primes up to LIM
static u32 *ap; static int nap;       // odd P2 numbers up to LIM
#define LIM 2000000
static inline void stats(u64 N, u32 *g, u32 *pm, u32 *w){
  *g=0; *pm=0; *w=0;
  for(int i=0;i<npr;i++){ u64 p=pr[i]; if(2*p>N) break; if(isprime(N-p)){ *g=(u32)p; break; } }
  for(int i=0;i<npr;i++){ u64 p=pr[i]; if(p+2>N) break; if(isP2(N-p)){ *pm=(u32)p; break; } }
  u64 best=0;
  for(int i=0;i<nap;i++){ u64 m=ap[i]; if(m+2>N) break; if(isprime(N-m)){ best=m; break; } }
  if(isP2(N-2)){ if(best==0||N-2<best) best=N-2; }   // even m forces p=2
  *w=(u32)best;
}
#define NB 64
int main(int argc,char**argv){
  u64 X = argc>1 ? strtoull(argv[1],0,10) : 100000000ULL;
  double t0=omp_get_wtime();
  u64 nb=(X>>1)+1, nw=(nb+63)/64+1;
  PB=malloc(nw*8); SB=malloc(nw*8); memset(PB,0xff,nw*8); CLR(PB,0);
  for(u64 i=1;(2*i+1)*(2*i+1)<=X;i++) if(GET(PB,i)){ u64 n=2*i+1; for(u64 j=(n*n)>>1;j<nb;j+=n) CLR(PB,j); }
  for(u64 i=nb;i<nw*64;i++) CLR(PB,i);
  double t1=omp_get_wtime();
  memcpy(SB,PB,nw*8);
  u64 nsemi=0;
  for(u64 i=1;(2*i+1)*(2*i+1)<=X;i++) if(GET(PB,i)){
    u64 q1=2*i+1, lim=X/q1; // q2 in [q1, lim]
    for(u64 j=i;2*j+1<=lim;j++) if(GET(PB,j)){ u64 m=q1*(2*j+1); SETB(SB,m>>1); nsemi++; }
  }
  double t2=omp_get_wtime();
  fprintf(stderr,"sieve primes %.2fs, odd semiprimes(%llu) %.2fs\n",t1-t0,(unsigned long long)nsemi,t2-t1);
  pr=malloc(sizeof(u32)*200000); npr=0; pr[npr++]=2;
  ap=malloc(sizeof(u32)*800000); nap=0;
  u64 lim=LIM<X?LIM:X;
  for(u64 n=3;n<=lim;n+=2){ if(GET(PB,n>>1)) pr[npr++]=(u32)n; if(GET(SB,n>>1)) ap[nap++]=(u32)n; }
  // ---- exact representation counts for requested N ----
  if(argc>2){
    FILE*f=fopen("exh_counts.txt","w");
    fprintf(f,"# N R1 R2   (R1=#{p prime<N: N-p prime}, R2=#{p prime<N: Omega(N-p)=2}; R=R1+R2)\n");
    for(int a=2;a<argc;a++){
      u64 N=strtoull(argv[a],0,10); if(N>X||N<4||(N&1)) continue;
      u64 R1=0,R2=0;
      if(isprime(N-2)) R1++; else if(isP2(N-2)) R2++;
      #pragma omp parallel for reduction(+:R1,R2) num_threads(6) schedule(static)
      for(long long i=1;i<(long long)(N>>1);i++) if(GET(PB,i)){ u64 p=2*i+1; u64 m=N-p; if(m<2) continue;
        if(isprime(m)) R1++; else if(isP2(m)) R2++; }
      fprintf(f,"%llu %llu %llu\n",(unsigned long long)N,(unsigned long long)R1,(unsigned long long)R2);
    }
    fclose(f);
  }
  // ---- exhaustive pass ----
  u64 edges[NB]; int ne=0; for(int j=1;j<=24;j++){ u64 e=(u64)floor(pow(10.0,j/2.0)+0.5); if(j==1) e=4; edges[ne++]=e; if(e>X) break; }
  const u64 BLK=1ULL<<17; // evens per block
  u64 nev=(X-4)/2+1, nblk=(nev+BLK-1)/BLK;
  u32 *bm=calloc(nblk*3,sizeof(u32));
  int NT=6;
  static u64 cnt[8][NB]; static double sg[8][NB],sp[8][NB],sw[8][NB]; static u32 mx[8][NB][3]; static u64 am[8][NB][3];
  #define HG 4096
  static u64 hp[8][HG], hw[8][HG], hg[8][HG];
  #pragma omp parallel for schedule(dynamic,8) num_threads(6)
  for(long long b=0;b<(long long)nblk;b++){
    int t=omp_get_thread_num(); u64 N0=4+2*BLK*(u64)b, N1=N0+2*BLK; if(N1>X+2) N1=X+2;
    int bin=0; while(bin+1<ne && edges[bin+1]<=N0) bin++;
    u32 m3[3]={0,0,0};
    for(u64 N=N0;N<N1;N+=2){
      while(bin+1<ne && edges[bin+1]<=N) bin++;
      u32 v[3]; stats(N,&v[0],&v[1],&v[2]);
      if(v[0]==0||v[1]==0||v[2]==0){
        #pragma omp critical
        { printf("COUNTEREXAMPLE-OR-OVERFLOW at N=%llu g=%u pmin=%u w=%u\n",(unsigned long long)N,v[0],v[1],v[2]); fflush(stdout);} }
      cnt[t][bin]++; sg[t][bin]+=v[0]; sp[t][bin]+=v[1]; sw[t][bin]+=v[2];
      for(int k=0;k<3;k++){ if(v[k]>mx[t][bin][k]){ mx[t][bin][k]=v[k]; am[t][bin][k]=N; } else if(v[k]==mx[t][bin][k] && N<am[t][bin][k]) am[t][bin][k]=N; if(v[k]>m3[k]) m3[k]=v[k]; }
      hg[t][v[0]<HG?v[0]:HG-1]++; hp[t][v[1]<HG?v[1]:HG-1]++; hw[t][v[2]<HG?v[2]:HG-1]++;
    }
    bm[3*b]=m3[0]; bm[3*b+1]=m3[1]; bm[3*b+2]=m3[2];
  }
  double t3=omp_get_wtime();
  fprintf(stderr,"exhaustive pass %.2fs\n",t3-t2);
  // merge
  FILE*f=fopen("exh_bins.txt","w");
  fprintf(f,"# X=%llu ; bins [lo,hi) over even N\n# lo hi count | max_g argmax mean_g | max_pmin argmax mean_pmin | max_w argmax mean_w\n",(unsigned long long)X);
  for(int bin=0;bin<ne;bin++){
    u64 c=0; double a=0,b2=0,c2=0; u32 M[3]={0,0,0}; u64 A[3]={0,0,0};
    for(int t=0;t<NT;t++){ c+=cnt[t][bin]; a+=sg[t][bin]; b2+=sp[t][bin]; c2+=sw[t][bin];
      for(int k=0;k<3;k++) if(mx[t][bin][k]>M[k]||(mx[t][bin][k]==M[k]&&mx[t][bin][k]&&am[t][bin][k]<A[k])){ M[k]=mx[t][bin][k]; A[k]=am[t][bin][k]; } }
    if(!c) continue;
    fprintf(f,"%llu %llu %llu | %u %llu %.4f | %u %llu %.4f | %u %llu %.4f\n",(unsigned long long)edges[bin],(unsigned long long)(bin+1<ne?edges[bin+1]:X+1),(unsigned long long)c,
      M[0],(unsigned long long)A[0],a/c,M[1],(unsigned long long)A[1],b2/c,M[2],(unsigned long long)A[2],c2/c);
  }
  fclose(f);
  f=fopen("exh_hist.txt","w"); fprintf(f,"# value count_g count_pmin count_w  (over all even N in [4,%llu]; last row = overflow >=%d)\n",(unsigned long long)X,HG-1);
  for(int v=0;v<HG;v++){ u64 a=0,b2=0,c=0; for(int t=0;t<NT;t++){ a+=hg[t][v]; b2+=hp[t][v]; c+=hw[t][v]; } if(a|b2|c) fprintf(f,"%d %llu %llu %llu\n",v,(unsigned long long)a,(unsigned long long)b2,(unsigned long long)c); }
  fclose(f);
  // records (running maxima), exact
  f=fopen("exh_records.txt","w"); fprintf(f,"# stat N value   (running-maximum records over even N in [4,%llu])\n",(unsigned long long)X);
  u32 run[3]={0,0,0}; const char*nm[3]={"g","pmin","w"};
  for(u64 b=0;b<nblk;b++){
    if(bm[3*b]>run[0]||bm[3*b+1]>run[1]||bm[3*b+2]>run[2]){
      u64 N0=4+2*BLK*b, N1=N0+2*BLK; if(N1>X+2) N1=X+2;
      for(u64 N=N0;N<N1;N+=2){ u32 v[3]; stats(N,&v[0],&v[1],&v[2]);
        for(int k=0;k<3;k++) if(v[k]>run[k]){ run[k]=v[k]; fprintf(f,"%s %llu %u\n",nm[k],(unsigned long long)N,v[k]); } }
    }
  }
  fclose(f);
  fprintf(stderr,"done total %.2fs; final records g=%u pmin=%u w=%u\n",omp_get_wtime()-t0,run[0],run[1],run[2]);
  return 0;
}
