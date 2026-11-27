// Recompute the middle-factor bounds with prefix sums of sorted residue counts.
// Input is the compact c-bin mass table and the a-bin edges.
function auditMiddle(inputs, startGroup=0, stopGroup=61) {
    const [bmax, edges, pi, groups]=inputs, B=4010000000000000000n;
    const sieve=new Uint8Array(bmax+1), ps=[], qs=[];
    for(let p=2;p<=bmax;++p) if(!sieve[p]){
        if(p>40000)ps.push(p);
        if(p>=11&&p<=89)qs.push(p);
        for(let k=p*p;k<=bmax;k+=p)sieve[k]=1;
    }
    function rank(x){
        let l=0,r=ps.length;
        while(l<r){const j=(l+r)>>1;if(ps[j]<=x)l=j+1;else r=j;}
        return l;
    }
    let raw=0n, answer=0n;
    for(const [lo,hi,na,loPi] of groups.slice(startGroup,stopGroup)) {
        const start=rank(lo), end=rank(hi);
        if(end-start!==na)throw Error("a-bin count");
        const ticks=new Map();
        for(let k=1;k<edges.length;++k) {
            if(edges[k]<=lo)continue;
            const low=Math.max(lo,edges[k-1]);
            const bound=Number((B-1n)/(BigInt(lo+1)*BigInt(low+1)));
            const cutoff=Math.min(edges[k],bound,bmax);
            if(cutoff<=lo)continue;
            const mass=pi[k]-(lo>edges[k-1]?loPi:pi[k-1]);
            const id=rank(cutoff);
            ticks.set(id,(ticks.get(id)||0)+mass);
        }
        const rows=[...ticks.entries()].sort((a,b)=>a[0]-b[0]);
        function extreme(d,phi,same) {
            const aa=new Uint32Array(d),bb=new Uint32Array(d);
            for(let i=start;i<end;++i)++aa[ps[i]%d];
            aa.sort();
            const prefix=new Uint32Array(phi+1);
            for(let i=0;i<phi;++i)prefix[i+1]=prefix[i]+aa[d-phi+i];
            const histogram=new Uint32Array(rows.at(-1)[0]-start+1);
            let i=start, bottom=0, top=0;
            histogram[0]=phi;
            return rows.map(([t])=>{
                for(;i<t;++i) {
                    const r=ps[i]%d,v=bb[r]++;
                    --histogram[v];++histogram[v+1];
                    if(v===bottom&&!histogram[v])++bottom;
                    if(v===top)++top;
                }
                let val=0,idx=0;
                for(let v=bottom;v<=top;++v) {
                    const c=histogram[v];
                    const sum=same?prefix[idx+c]-prefix[idx]:prefix[phi-idx]-prefix[phi-idx-c];
                    val+=sum*v;
                    idx+=c;
                }
                if(idx!==phi||!Number.isSafeInteger(val))throw Error("extremum");
                return val;
            });
        }
        const singles=qs.map(q=>extreme(q,q-1,false)), pairs=qs.map(()=>[]);
        for(let j=0;j<qs.length;++j)for(let i=0;i<j;++i)
            pairs[i][j]=pairs[j][i]=extreme(qs[i]*qs[j],(qs[i]-1)*(qs[j]-1),true);
        for(let k=0;k<rows.length;++k) {
            const [t,mass]=rows[k], all=(t-start)*na, used=[];
            const indexes=qs.map((q,i)=>i).sort((a,b)=>singles[b][k]-singles[a][k]);
            let saving=0;
            for(const i of indexes) {
                let d=singles[i][k];
                for(const j of used)d-=pairs[i][j][k];
                if(d>0){used.push(i);saving+=d;}
            }
            if(!Number.isSafeInteger(all)||saving>all||mass<0)throw Error("row integral");
            raw+=BigInt(all)*BigInt(mass);
            answer+=BigInt(all-saving)*BigInt(mass);
        }
    }
    return [String(raw),String(answer)];
}
if(typeof require!=='undefined' && require.main===module){
    const inputs=JSON.parse(require('node:fs').readFileSync(0,'utf8'));
    console.log(auditMiddle(inputs,...process.argv.slice(2).map(Number)));
}
