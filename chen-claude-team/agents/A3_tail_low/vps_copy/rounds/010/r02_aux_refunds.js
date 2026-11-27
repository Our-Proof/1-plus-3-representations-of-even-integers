// Exact BigInt stop-tree; floating point only selects admissible affine profiles.
const data=require('./r02_short_ref_profiles.json');
function calc(p,anchor){
  const B=4010000000000000000n, rows=p.primes.filter(r=>r[0]!=3 && r[0]!=anchor);
  const old=[p.hi,p.lo].map(xs=>xs.map(([n,c,s])=>({n:BigInt(n),c:BigInt(c),s:BigInt(s),nd:Number(n),cd:c,sd:s})));
  const short=new Map;
  function lines(f,disc,lo){
    let k=Math.floor(Math.log2(f)),dc=Math.floor(disc/1024), key=k*100000+2*dc+lo;
    let z=short.get(key); if(z)return z;
    let fs=2**k, s0=dc*1024, pool=new Set(), a=old[lo];
    for(let ff of [fs,1.5*fs,2*fs-1])for(let dd of [s0,s0+512,s0+1023]){
      let rs=a.map((v,i)=>[(lo?1:-1)*v.nd/ff-v.cd-v.sd*dd,i]).sort((u,v)=>v[0]-u[0]);
      for(let j=0;j<3;j++)pool.add(rs[j][1]);
    }
    z=[...pool].map(i=>a[i]);short.set(key,z);return z;
  }
  function raw(f,d,lo){
    let ff=BigInt(f),dd=BigInt(d),z=null;
    for(const r of lines(f,d,lo)){
      let v=lo?r.n/ff-r.c-r.s*dd:(r.n+ff-1n)/ff+r.c+r.s*dd;
      if(z===null||(lo?v>z:v<z))z=v;
    }return z;
  }
  let count=0;
  function visit(d,f,lx,dy,w,stop,lo){
    count++;let v=raw(f,dy,lo);
    if(!lo){
      let q=B/BigInt(d)+1n;if(q<v)v=q;
      if(lx<p.span){
        q=2000n*B/(BigInt(f)*BigInt(p.span-lx))+1n+2000000n+(2n**BigInt(w))*(2003000000n/BigInt(d)+1n);
        if(q<v)v=q;
      }
    }
    for(let j=0;j<stop;j++){
      if(lo&&v<=0n)return 0n;
      let [q,lg,ds]=rows[j],nf=f*(q-1),nd=dy+ds,dp=d*q;
      if(!Number.isSafeInteger(nf)||!Number.isSafeInteger(dp))throw Error('unsafe exact integer');
      if(!lo&&raw(nf,nd,1)<=0n)break;
      v-=visit(dp,nf,lx+lg,nd,w+1,j,1-lo);
    }
    return v>0n?v:0n;
  }
  const a=p.primes.find(r=>r[0]===3);
  const b=p.primes.find(r=>r[0]===anchor); let v=visit(3*anchor,2*(anchor-1),a[1]+b[1],a[2]+b[2],2,rows.length,1)-5000n-2005000000n;
  return {bound:String(v),nodes:count,boxes:short.size};
}
for(let r of [17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113])for(let t of [1,80])console.log(JSON.stringify({r,t,...calc(data[t],r)}));
