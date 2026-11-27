// Reproducible V8/Node generation of the fixed sieve-tree signed-mask certificate.
// Float only selects a subset of independently admissible affine AP envelopes.
const fs=require('fs'),path=require('path'),profiles=require('./r02_short_ref_profiles.json');
function record(p){
  const B=4010000000000000000n, rows=p.primes.filter(r=>r[0]!=3);
  const primes=rows.map(r=>r[0]).filter(q=>q<=307);
  const bits=new Map(primes.map((q,i)=>[q,1n<<BigInt(i)]));
  const old=[p.hi,p.lo].map(xs=>xs.map(([n,c,s])=>({n:BigInt(n),c:BigInt(c),s:BigInt(s),nd:Number(n),cd:c,sd:s})));
  const short=new Map;
  function lines(f,disc,lo){
    let k=Math.floor(Math.log2(f)),dc=Math.floor(disc/1024),key=k*100000+2*dc+lo;
    let z=short.get(key);if(z)return z;
    let fs=2**k,s0=dc*1024,pool=new Set(),a=old[lo];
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
  const cap=4200000,mask=new BigUint64Array(cap),value=new BigInt64Array(cap);
  let at=0,zero=0n,count=0;
  function visit(d,f,lx,dy,w,stop,lo,m){
    count++;
    let base=at,z0=zero;
    let v=raw(f,dy,lo);
    if(!lo){
      let q=B/BigInt(d)+1n;if(q<v)v=q;
      if(lx<p.span){
        q=2000n*B/(BigInt(f)*BigInt(p.span-lx))+1n+2000000n+(2n**BigInt(w))*(2003000000n/BigInt(d)+1n);
        if(q<v)v=q;
      }
    }
    let signed=lo?v:-v;
    if(m===0n)zero+=signed;
    else{
      if(at>=cap || signed>=2n**63n || signed<-(2n**63n))throw Error('typed array capacity');
      mask[at]=m;value[at]=signed;at++;
    }
    for(let j=0;j<stop;j++){
      if(lo&&v<=0n){at=base;zero=z0;return 0n;}
      let [q,lg,ds]=rows[j],nf=f*(q-1),nd=dy+ds,dp=d*q;
      if(!Number.isSafeInteger(nf)||!Number.isSafeInteger(dp))throw Error('unsafe exact integer');
      if(!lo&&raw(nf,nd,1)<=0n)break;
      v-=visit(dp,nf,lx+lg,nd,w+1,j,1-lo,m|(bits.get(q)||0n));
    }
    if(lo&&v<=0n){at=base;zero=z0;return 0n;}
    if(!lo&&v<0n)throw Error('negative upper node');
    return v;
  }
  const a=p.primes.find(r=>r[0]===3);
  let v=visit(3,2,a[1],a[2],1,rows.length,1,0n);
  let cells=new Map,check=zero;
  for(let i=0;i<at;i++){cells.set(mask[i],(cells.get(mask[i])||0n)+value[i]);check+=value[i];}
  if(check!==v)throw Error('root polynomial mismatch');
  console.log(JSON.stringify({count,retained:at,cells:cells.size,root:String(v-5000n-2005000000n)}));
  return {primes,cells,v:v-5000n-2005000000n};
}
let a=record(profiles[80]),b=record(profiles[1]);
if(a.primes.join(',')!==b.primes.join(','))throw Error('prime mask ordering');
let M=new Map;
for(let[m,w]of a.cells)M.set(m,(M.get(m)||0n)+952077n*w);
for(let[m,w]of b.cells)M.set(m,(M.get(m)||0n)+47923n*w);
let ps=a.primes,idx=ps.map((p,i)=>[p,i]).filter(z=>z[0]>=17),n=ps.length;
let gs=ps.map(()=>0n),neg=ps.map(()=>ps.map(()=>0n)),pos=ps.map(()=>ps.map(()=>0n)),maxBits=0;
for(let[m,w]of M){let ix=[];for(let [p,i]of idx)if((m>>BigInt(i))&1n){ix.push(i);gs[i]-=w;}
  maxBits=Math.max(maxBits,ix.length);
  for(let j=0;j<ix.length;j++)for(let k=0;k<j;k++)if(w<0n)neg[ix[j]][ix[k]]-=w;else pos[ix[j]][ix[k]]+=w;
}
const put=(file,text)=>fs.writeFileSync(path.join(__dirname,file),text);
put('r02_tree_mask_meta.json',JSON.stringify({root:String(952077n*a.v+47923n*b.v),scale:1000000,max_bits:maxBits})+'\n');
put('r02_tree_mask_singles.tsv','p\tgain_numerator\n'+idx.map(([p,i])=>`${p}\t${gs[i]}`).join('\n')+'\n');
let rows=[];for(let[p,i]of idx)for(let[q,j]of idx)if(j<i)rows.push([q,p,neg[i][j],pos[i][j]].join('\t'));
put('r02_tree_mask_pairs.tsv','p\tq\tnegative_mass\tpositive_mass\n'+rows.join('\n')+'\n');
