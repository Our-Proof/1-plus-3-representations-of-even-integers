// Independent rank injection using a pair-by-pair maximal prefix and CRT inclusion-exclusion.
function certify(H,z) {
  const wheels=[3,5,7,11,13], W=15015, R=17n, S=16n;
  const flags=new Uint8Array(2000001), primes=[];
  for(let n=2;n<flags.length;n++) {
    if(flags[n])continue;
    primes.push(n);
    for(let j=n*n;j<flags.length;j+=n)flags[j]=1;
  }
  function exactPi(x) {
    let l=0,r=primes.length;
    while(l<r) { const m=(l+r)>>1; if(primes[m]<=x)l=m+1;else r=m; }
    return l;
  }
  function lowerPi(x) {
    if(x<=2000000n)return exactPi(Number(x));
    const k=BigInt(x.toString(2).length-1), a=x-(1n<<k), b=x+(1n<<k);
    const d=b**9n*(b*b-a*a), basis=3465n*1000000n*d;
    let num=k*693148n*3465n*d-basis/2n;
    for(const t of [1n,3n,5n,7n,9n])
      num+=2000000n*(3465n/t)*a**t*b**(9n-t)*(b*b-a*a);
    num+=2000000n*315n*a**11n;
    return Number(x*basis/num);
  }
  const bins=[];
  let an=BigInt(z),ad=1n, prev=exactPi(z), cap=0;
  while(BigInt(z)**3n*R**BigInt(cap+4)<=H*S**BigInt(cap+4))cap++;
  for(let j=0;j<=cap;j++) {
    an*=R;ad*=S;
    const edge=(an-1n)/ad, pi=Math.max(prev,lowerPi(edge));
    bins.push({edge:Number(edge),count:BigInt(pi-prev),upper:pi});
    prev=pi;
  }
  const I=Math.floor(cap/3);
  const pairs=Array(I+1).fill(0n);
  for(let j=1;j<=cap;j++)for(let k=j;k<=cap;k++){
    const i=Math.min(I,j-1,cap-j-k);
    if(i<0)break;
    const x=bins[j].count,y=bins[k].count;
    pairs[i]+=j===k?x*(x+1n)/2n:x*y;
  }
  const div=[1], mu=[1];
  for(const q of wheels) {const n=div.length;for(let i=0;i<n;i++){div.push(div[i]*q);mu.push(-mu[i]);}}
  const counts=div.map(d=>new Int32Array(d));
  const divisors=div.map(K=>div.map((d,i)=>[d,i]).filter(([d])=>K%d===0));
  const units=div.map(K=>{
    const u=[];
    for(let i=0;i<K;i++)if(wheels.every(q=>K%q!==0||i%q!==0))u.push(i);
    return u;
  });
  let cp=exactPi(z);
  const result=div.map(()=>0n);
  for(let i=0;i<=I;i++) {
    const end=exactPi(bins[i].edge);
    if(end!==bins[i].upper)throw new Error('inexact first factor prefix');
    while(cp<end){
      const p=primes[cp++];
      for(let j=0;j<div.length;j++)counts[j][p%div[j]]++;
    }
    if(!pairs[i])continue;
    for(let k=0;k<div.length;k++) {
      let low=1e9;
      for(const t of units[k]) {
        let value=0;
        for(const [d,j] of divisors[k])value+=mu[j]*counts[j][t%d];
        low=Math.min(low,value);
      }
      result[k]+=BigInt(low)*pairs[i];
    }
  }
  const out={};
  for(let k=0;k<div.length;k++)out[W/div[k]]=String(result[k]);
  const top=BigInt(z)**3n*R**BigInt(cap+3)/S**BigInt(cap+3);
  return {cap,lastPrefix:bins[I].edge,top:String(top),out};
}
if(typeof require!=='undefined'&&require.main===module)
  console.log(JSON.stringify(certify(3999999999999960000n,30000)));
