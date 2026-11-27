// Shared marginal exact concave resource allocation for a true conductor star.
// Requires run(cfg,limit,hooks) from r03_A12_lowbatch.js.
function starRun(cfg){
 const p=cfg.sharedP, WPS=[3,5,7,11,13], captured=new Map();
 const capture=(h,pl,units)=>captured.set(h.h,{h,units,plans:pl.map(x=>({
   T:x.p.T,q:x.p.q,lo:x.p.lo,hi:x.p.hi,L:x.p.L,U:x.p.U,m:x.m,weights:x.weights.slice()
 }))});
 const ordinary=run(cfg,null,{single:capture,pair:capture});
 const allResults=new Map([...ordinary.singles,...ordinary.pairs].map(x=>[x.h,x]));
 const gcd=(a,b)=>{while(b){const t=a%b;a=b;b=t;}return a;};
 const lcm=(a,b)=>a/gcd(a,b)*b;
 const prod=xs=>xs.reduce((a,b)=>a*b,1);
 const contains=(T,S)=>S.every(x=>T.includes(x));
 const trkey=T=>T.join(',');
 function subgroupMap(T,T0){
   const ds=T.map(x=>x-1),ss=[];let a=1;for(let d of ds){ss.push(a);a*=d;}
   const d0=T0.map(x=>x-1),s0=[];let b=1;for(let d of d0){s0.push(b);b*=d;}
   const ix=T0.map(x=>T.indexOf(x));if(ix.some(x=>x<0))throw Error('projection subset');
   const map=new Int32Array(a);
   for(let i=0;i<a;i++){let j=0;for(let k=0;k<ix.length;k++)j+=(Math.floor(i/ss[ix[k]])%ds[ix[k]])*s0[k];map[i]=j;}
   return {map,ng0:b};
 }
 function pick(h,T0){
   const r=allResults.get(h),best=r.all.find(x=>contains(x.T,T0));
   if(!best)return null;
   const data=captured.get(h),plan=data.plans.find(x=>x.q===best.q&&trkey(x.T)===trkey(best.T));
   if(!plan)throw Error('missing captured projection');
   return {data,plan,best};
 }
 function grouped(leaf,T0){
   const {data,plan}=leaf,{map,ng0}=subgroupMap(plan.T,T0),ng=(p-1)*ng0;
   if(map.length!==plan.m)throw Error('dimension map');
   let arr=Array.from({length:ng},()=>[]);
   for(let i=0;i<data.units.length;i++){
      let b=(data.units[i]%p-1)*ng0;
      if(b<0)throw Error('nonunit shared p');
      for(let j=0;j<plan.m;j++){arr[b+map[j]].push(plan.weights[i*plan.m+j]);}
   }
   let k=arr[0].length;if(!k||!arr.every(v=>v.length===k))throw Error('unequal groups');
   return {arr,k};
 }
 function scaledWeight(w,leaf,D){
   let den=BigInt(leaf.best.den),v=BigInt(w);
   if(leaf.data.h.h===p){
      const coeff=BigInt(w>=0?cfg.coef_hi:cfg.coef_lo);
      den*=BigInt(cfg.coef_scale);v*=coeff;
   }
   if(D%den)throw Error('nonintegral scale');
   return v*(D/den);
 }
 // For a fixed group total t, fill highest weights first, after per-class lo.
 // Return exact value at Lg and the nonincreasing slopes on [Lg,Ug].
 function profile(ws,leaf,D,Lg,Ug){
   ws.sort((a,b)=>b-a);
   const lo=leaf.plan.lo,hi=leaf.plan.hi,cap=hi-lo,k=ws.length;
   if(Lg<k*lo||Ug>k*hi||Lg>Ug)throw Error('invalid group interval');
   const weights=ws.map(w=>scaledWeight(w,leaf,D));
   let base=weights.reduce((a,b)=>a+b,0n)*BigInt(lo);
   let e=Lg-k*lo,R=Ug-Lg,segs=[];
   for(let w of weights){
     let z=Math.min(e,cap);base+=BigInt(z)*w;e-=z;
     let rem=cap-z;
     if(!e&&rem&&R){let add=Math.min(rem,R);segs.push([add,w]);R-=add;}
   }
   if(e!==0||R!==0)throw Error('incomplete profile');
   for(let i=1;i<segs.length;i++)if(segs[i][1]>segs[i-1][1])throw Error('nonconcave leaf');
   return {base,segs};
 }
 function merge(profs,R){
   let base=profs.reduce((a,b)=>a+b.base,0n);
   if(!R)return {base,segs:[]};
   let at=profs.map(()=>0),left=profs.map(x=>x.segs[0][0]),segs=[];
   while(R>0){
     let len=Math.min(R,...left),slope=0n;
     if(len<=0)throw Error('zero segment');
     for(let i=0;i<profs.length;i++)slope+=profs[i].segs[at[i]][1];
     if(segs.length&&slope>segs[segs.length-1][1])throw Error('nonconcave sum');
     segs.push([len,slope]);R-=len;
     for(let i=0;i<profs.length;i++){
       left[i]-=len;
       if(!left[i]&&R){at[i]++;left[i]=profs[i].segs[at[i]][0];}
     }
   }
   return {base,segs};
 }
 function optimize(base,segs,L,U){
   if(!(0<=L&&L<=U&&U<=segs.reduce((a,b)=>a+b[0],0)))throw Error('invalid total extra range');
   let pos=0;for(let [d,s] of segs)if(s>0n)pos+=d;
   let n=Math.max(L,Math.min(U,pos));
   segs.sort((a,b)=>a[1]>b[1]?-1:a[1]<b[1]?1:0);
   for(let [d,s] of segs){let z=Math.min(d,n);base+=BigInt(z)*s;n-=z;if(!n)break;}
   if(n)throw Error('extra mass not filled');
   return base;
 }
 function independent(leaf,D){
   const pl=leaf.plan,k=pl.weights.length;
   const L=Math.max(pl.L,k*pl.lo),U=Math.min(pl.U,k*pl.hi);
   const prof=profile(Array.from(pl.weights),leaf,D,L,U);
   return optimize(prof.base,prof.segs,0,U-L);
 }
 function joint(common,incSingle){
   const T0=common.T;
   const hs=cfg.pair.map(x=>x.h);if(incSingle)hs.push(p);
   const leaves=hs.map(h=>pick(h,T0));
   if(leaves.some(x=>x===null))return null;
   let D=1n;for(let leaf of leaves){
      let den=BigInt(leaf.best.den);
      if(leaf.data.h.h===p)den*=BigInt(cfg.coef_scale);
      D=lcm(D,den);
   }
   let group=leaves.map(x=>grouped(x,T0)),ng=group[0].arr.length;
   if(!group.every(x=>x.arr.length===ng))throw Error('group size');
   const Lg=Math.max(common.lo,...leaves.map((x,i)=>x.plan.lo*group[i].k));
   const Ug=Math.min(common.hi,...leaves.map((x,i)=>x.plan.hi*group[i].k));
   const TL=Math.max(common.L,...leaves.map(x=>x.plan.L)),TU=Math.min(common.U,...leaves.map(x=>x.plan.U));
   if(Lg>Ug||TL>TU)throw Error('inadmissible margins');
   let base=0n,segs=[];
   for(let g=0;g<ng;g++){
      let profs=leaves.map((x,i)=>profile(group[i].arr[g],x,D,Lg,Ug));
      let m=merge(profs,Ug-Lg);base+=m.base;segs.push(...m.segs);
   }
   const n0=ng*Lg,L=Math.max(0,TL-n0),U=Math.min(ng*(Ug-Lg),TU-n0);
   const num=optimize(base,segs,L,U);
   const separate=leaves.reduce((s,x)=>s+independent(x,D),0n);
   if(num>separate)throw Error('joint must not exceed same projections separate');
   return {T0,withSingle:incSingle,q0:common.q,ng,Lg,Ug,TL,TU,
      chosen:leaves.map(x=>({h:x.data.h.h,q:x.plan.q,T:x.plan.T})),
      num:String(num),den:String(D),separate:String(separate),
      saving:String(separate-num)};
 }
 let results=[];
 for(let common of cfg.shared)for(let flag of [false,true]){
    let x=joint(common,flag);if(x)results.push(x);
 }
 return {ordinary,results};
}
