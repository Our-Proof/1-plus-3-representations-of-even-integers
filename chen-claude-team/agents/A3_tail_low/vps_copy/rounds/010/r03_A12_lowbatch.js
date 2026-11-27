// Exact V8 low-conductor signed primitive batch on the true Rtri geometry.
// run(cfg,limit) uses only integer operations on safe binary64 integers.
function run(cfg,limit=null,hooks=null) {
 const WPS=[3,5,7,11,13],DIMS=WPS.map(x=>x-1),W=15015,PH=5760,ST=[];
 let d=1;for(let r of DIMS){ST.push(d);d*=r;}if(d!==PH)throw Error('PH');
 const gcd=(a,b)=>{while(b){let r=a%b;a=b;b=r;}return a;};
 const WI=new Int32Array(W);WI.fill(-1);
 for(let w=0;w<W;w++)if(gcd(w,W)===1){
   let i=0;for(let j=0;j<WPS.length;j++)i+=(w%WPS[j]-1)*ST[j];WI[w]=i;
 }
 const sieve=new Uint8Array(30001);sieve.fill(1);sieve[0]=sieve[1]=0;
 for(let p=2;p*p<=30000;p++)if(sieve[p])for(let k=p*p;k<=30000;k+=p)sieve[k]=0;
 const P=[];for(let p=5001;p<=30000;p++)if(sieve[p])P.push(p);
 if(P.length!==2576)throw Error('true prime population');
 const U=new Uint32Array(cfg.population_ab),VW=new Uint16Array(cfg.population_ab),raw0=new Int32Array(PH);
 let n=0;
 for(let i=0;i<P.length;i++)for(let j=i+1;j<P.length;j++){
   let m=P[i]*P[j];if(m>cfg.product_limit)break;
   let w=WI[m%W];if(w<0||n>=U.length)throw Error('AB');
   U[n]=m;VW[n]=w;raw0[w]++;n++;
 }
 if(n!==cfg.population_ab)throw Error('triangle cardinality');
 function complement(raw,b){
   for(let j=0;j<DIMS.length;j++){
     let r=DIMS[j],s=ST[j],block=r*s;
     for(let a=0;a<PH;a+=block)for(let k=0;k<s;k++){
       let i=b+a+k,t=0;
       for(let v=0;v<r;v++)t+=raw[i+v*s];
       for(let v=0;v<r;v++)raw[i+v*s]=t-raw[i+v*s];
     }
   }
 }
 complement(raw0,0);
 let sum0=0;for(let v of raw0)sum0+=v;
 if(sum0!==n*1485)throw Error('full wheel transform');
 const maps=new Map();
 function map(T){
   let key=T.join(',');if(maps.has(key))return maps.get(key);
   const ids=T.map(r=>WPS.indexOf(r)),ds=ids.map(i=>DIMS[i]),s=[];
   let m=1;for(let r of ds){s.push(m);m*=r;}
   let a=new Uint16Array(PH);
   for(let v=0;v<PH;v++){
      let k=0;for(let j=0;j<ids.length;j++)k+=(Math.floor(v/ST[ids[j]])%ds[j])*s[j];a[v]=k;
   }
   const ans={m,a};maps.set(key,ans);return ans;
 }
 function plans(cfg){
   return cfg.props.map(p=>{const {m,a}=map(p.T);let weights=new Int32Array(cfg.phi*m);weights.fill(-2147483648);return {p,m,a,weights};});
 }
 function project(plans,row,i){
   for(let x of plans){
      const {m,a,weights}=x;let off=i*m;
      for(let v=0;v<PH;v++){let k=off+a[v];if(row[v]>weights[k])weights[k]=row[v];}
   }
 }
 function lp(p,w){
   w.sort();let n=w.length,lo=p.lo,hi=p.hi,cap=hi-lo;
   if(w[0]===-2147483648)throw Error('missing projected class');
   let L=Math.max(0,p.L-n*lo),U=Math.min(n*cap,p.U-n*lo);
   if(!(0<=L&&L<=U))throw Error('empty AP LP');
   let maxabs=Math.max(Math.abs(w[0]),Math.abs(w[n-1]));
   if(!Number.isSafeInteger(maxabs*p.U))throw Error('unsafe exact bound sum');
   let sum=0,positives=0;for(let v of w){sum+=v;if(v>0)positives++;}
   if(!Number.isSafeInteger(sum)||!Number.isSafeInteger(lo*sum))throw Error('unsafe baseline');
   let add=Math.max(L,Math.min(U,cap*positives)),v=lo*sum;
   for(let j=n-1;j>=0&&add;j--){let z=Math.min(cap,add);v+=z*w[j];add-=z;}
   if(add!==0||!Number.isSafeInteger(v))throw Error('bad LP');
   return v;
 }
 function finish(cfg,pl){
   let rr=pl.map(x=>({q:x.p.q,T:x.p.T,num:lp(x.p,x.weights),den:cfg.phi}));
   rr.sort((a,b)=>a.num-b.num);
   return {h:cfg.h,ps:cfg.ps,best:rr[0],all:rr};
 }
 const dps=new Map(),singles=[],pairs=[];
 const usedSingles=cfg.single;
 for(let h of usedSingles){
   let p=h.h,f=p-1,raw=new Int32Array(f*PH),pl=plans(h);
   for(let k=0;k<n;k++){let u=U[k]%p;if(!u)throw Error('nonunit p');raw[(u-1)*PH+VW[k]]++;}
   let check=new Int32Array(PH),row=new Int32Array(PH);
   for(let i=0;i<f;i++){
     let off=i*PH;complement(raw,off);
     for(let v=0;v<PH;v++){
       check[v]+=raw[off+v];
       let z=f*raw[off+v]-raw0[v];
       if(z<-(2**31)||z>=2**31)throw Error('unsafe dp');
       raw[off+v]=z;row[v]=-z;
     }
     project(pl,row,i);
   }
   for(let v=0;v<PH;v++)if(check[v]!==raw0[v])throw Error('single marginal row sum');
   if(pl.length){
      if(hooks&&hooks.single)hooks.single(h,pl,Array.from({length:f},(_,i)=>i+1));
      singles.push(finish(h,pl));
   }
   dps.set(p,raw);
 }
 for(let h of cfg.pair){
   if(limit!==null&&h.h>limit)continue;
   let [p,q]=h.ps,f=h.phi,mod=h.h,raw=new Int32Array(f*PH),pl=plans(h);
   let ix=new Int32Array(mod);ix.fill(-1);let units=[];
   for(let u=1;u<mod;u++)if(u%p&&u%q){ix[u]=units.length;units.push(u);}
   if(units.length!==f)throw Error('phi');
   for(let k=0;k<n;k++){
     let u=ix[U[k]%mod];if(u<0)throw Error('nonunit pq');raw[u*PH+VW[k]]++;
   }
   let dp=dps.get(p),dq=dps.get(q),check=new Int32Array(PH),row=new Int32Array(PH);
   for(let i=0;i<f;i++){
     let off=i*PH,u=units[i],a=(u%p-1)*PH,b=(u%q-1)*PH;complement(raw,off);
     for(let v=0;v<PH;v++){
       check[v]+=raw[off+v];
       let z=f*raw[off+v]-raw0[v]-dp[a+v]-dq[b+v];
       if(z<-(2**31)||z>=2**31)throw Error('unsafe primitive');
       row[v]=z;
     }
     project(pl,row,i);
   }
   for(let v=0;v<PH;v++)if(check[v]!==raw0[v])throw Error('pair marginal row sum');
   if(hooks&&hooks.pair)hooks.pair(h,pl,units);
   pairs.push(finish(h,pl));
 }
 return {trueab:n,singles,pairs};
}
