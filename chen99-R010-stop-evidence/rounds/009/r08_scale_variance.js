// For any residue permutation, Cauchy bounds the dot product of two histograms.
// A cumulative second moment is shared by all first-prime bins at the same d.
function variancePoly(input,base=7,maxQ=89) {
    const [max,edges,pi,groups,height,z]=input,H=BigInt(height);
    const flags=new Uint8Array(max+1),primes=[],qs=[];
    for(let p=2;p<=max;p++)if(!flags[p]){
        for(let j=p*p;j<=max;j+=p)flags[j]=1;
        if(p>z)primes.push(p);
        if(base<p&&p<=maxQ)qs.push(p);
    }
    function rank(x){let a=0,b=primes.length;while(a<b){const m=(a+b)>>1;if(primes[m]<=x)a=m+1;else b=m;}return a;}
    const ticksSet=new Set(), rect=[];
    for(const [lo,hi,na,startPi] of groups){
        const start=rank(lo),end=rank(hi);
        if(end-start!==na)throw Error('invalid first prime mass');
        ticksSet.add(start);
        const tabs=new Map();
        for(let j=0;j+1<edges.length;j++){
            if(edges[j+1]<=lo)continue;
            const low=Math.max(lo,edges[j]);
            const last=Math.min(max,edges[j+1],Number(H/(BigInt(lo+1)*BigInt(low+1))));
            if(last<=lo)break;
            const tick=rank(last);
            const c=pi[j+1]-(edges[j]>=lo?pi[j]:startPi);
            if(c<0)throw Error('negative mass');
            ticksSet.add(tick);
            tabs.set(tick,(tabs.get(tick)||0)+c);
        }
        rect.push({start,end,na,rows:[...tabs].map(([tick,c])=>({tick,c,nb:tick-start}))});
    }
    const ticks=[...ticksSet].sort((a,b)=>a-b);
    function sqrtHi(n){
        if(!Number.isSafeInteger(n)||n<0)throw Error('variance overflow');
        let a=Math.ceil(Math.sqrt(n));
        if(a*a<n)a++;
        return a;
    }
    function coeff(d,phi,lower) {
        const freq=new Uint32Array(d);
        const cumul=new Map();let sum=0,pos=0;
        for(const t of ticks){
            for(;pos<t;pos++){
                const residue=primes[pos]%d;
                sum+=2*freq[residue]+1;
                freq[residue]++;
            }
            cumul.set(t,sqrtHi(phi*sum-t*t));
        }
        return rect.map(({start,end,na,rows})=>{
            const fa=new Uint32Array(d);let s=0;
            for(let i=start;i<end;i++){
                const residue=primes[i]%d;
                s+=2*fa[residue]+1;
                fa[residue]++;
            }
            const a=sqrtHi(phi*s-na*na), l=cumul.get(start);
            return rows.map(({tick,nb})=>{
                const e=a*(l+cumul.get(tick)),n=na*nb;
                if(!Number.isSafeInteger(e+n))throw Error('dot overflow');
                return lower?Math.max(0,Math.ceil((n-e)/phi)):Math.min(n,Math.floor((n+e)/phi));
            });
        });
    }
    const ss=qs.map(q=>coeff(q,q-1,true)),pp=qs.map(()=>[]);
    for(let i=0;i<qs.length;i++)for(let j=0;j<i;j++)pp[i][j]=pp[j][i]=coeff(qs[i]*qs[j],(qs[i]-1)*(qs[j]-1),false);
    const S=qs.map(()=>0n),P=qs.map(()=>qs.map(()=>0n));let gross=0n,empty=0n;
    rect.forEach(({na,rows},g)=>rows.forEach(({c,nb},k)=>{
        const order=qs.map((_,i)=>i).sort((i,j)=>ss[j][g][k]-ss[i][g][k]);
        const used=[];let save=0;const mass=BigInt(c);
        for(const i of order){
            let inc=ss[i][g][k];
            for(const j of used)inc-=pp[i][j][g][k];
            if(inc<=0)continue;
            S[i]+=mass*BigInt(ss[i][g][k]);
            for(const j of used)P[Math.max(i,j)][Math.min(i,j)]+=mass*BigInt(pp[i][j][g][k]);
            used.push(i);save+=inc;
        }
        gross+=mass*BigInt(na*nb);
        empty+=mass*BigInt(na*nb-save);
    }));
    return {qs,z,gross:String(gross),empty:String(empty),single:S.map(String),pair:P.map((r,i)=>r.slice(0,i).map(String))};
}
if(typeof require!=='undefined' && require.main===module) {
    const input=JSON.parse(require('node:fs').readFileSync(0,'utf8'));
    console.log(JSON.stringify(variancePoly(input,...process.argv.slice(2).map(Number))));
}
