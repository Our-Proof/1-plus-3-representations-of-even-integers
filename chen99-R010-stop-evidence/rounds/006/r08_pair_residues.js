// Fix the true c. On each enclosing rectangle a,b are both true primes.
// For any target residue u the map r -> u/r permutes the unit residues.
// The rearrangement inequality bounds the number of products ab=u.
function pairResidues(groups, maxQ=89, step=16, primeBase=7, multi=0) {
    let cutoff=40000;
    if(typeof groups[0]==='number') {
        const [top,cedges,prefix,g]=groups;
        const height=groups[4]?BigInt(groups[4]):4009999999999999999n;
        cutoff=groups[5]||cutoff;
        groups=g.map(([lo,hi,az,rankLo])=>{
            const tab=new Map();
            for(let i=0;i+1<cedges.length;i++){
                const u=cedges[i],v=cedges[i+1];
                if(v<=lo)continue;
                const t=Math.min(v,top,Number(height/(BigInt(lo+1)*BigInt(Math.max(lo,u)+1))));
                if(t<=lo)break;
                const mass=prefix[i+1]-(u>=lo?prefix[i]:rankLo);
                tab.set(t,(tab.get(t)||0n)+BigInt(az)*BigInt(mass));
            }
            return [lo,[...tab].sort((a,b)=>a[0]-b[0]),hi,az];
        });
    }
    const max=groups.reduce((x,g)=>Math.max(x,g[1].at(-1)[0],(g[2]||g[0]+Math.floor(g[0]/step))),0);
    const flag=new Uint8Array(max+1),ps=[],qs=[];
    for(let p=2;p<=max;p++)if(!flag[p]){
        for(let j=p*p;j<=max;j+=p)flag[j]=1;
        if(p>cutoff)ps.push(p);
        if(primeBase<p&&p<=maxQ)qs.push(p);
    }
    function rank(t){let l=0,h=ps.length;while(l<h){const m=(l+h)>>1;if(ps[m]<=t)l=m+1;else h=m;}return l;}
    const masks=multi===2;
    const polyS=qs.map(()=>0n),polyP=qs.map(()=>qs.map(()=>0n));
    const omit=multi===1?[[],[7],[11],[13],[17],[11,13]]:[[]];
    const totals=omit.map(()=>0n);let gross=0n;
    for(const [lo,rows,hi,expectedA] of groups){
        const ticks=rows.map(r=>rank(r[0])),end=hi||lo+Math.floor(lo/step);
        const start=rank(lo),atop=rank(end),na=atop-start;
        if(expectedA!==undefined&&expectedA!==na)throw Error('a mass differs from input');
        if(!na){if(rows.some(r=>BigInt(r[1])!==0n))throw Error('nonempty product');continue;}
        const c=rows.map(r=>{const v=BigInt(r[1]);if(v%BigInt(na)!==0n)throw Error('indivisible row mass');return v/BigInt(na)});
        function profile(d,phi,lower){
            const A=new Uint32Array(d),D=new Uint32Array(d);
            for(let i=start;i<atop;i++)A[ps[i]%d]++;
            const levels=new Map();
            for(const v of A)levels.set(v,(levels.get(v)||0)+1);
            levels.set(0,levels.get(0)-(d-phi));
            const al=[...levels].filter(row=>row[1]).sort((a,b)=>a[0]-b[0]);
            const range=rows.at(-1)[0]-lo;
            const maxResidueCount=Math.min(ticks.at(-1)-start,Math.floor(range/d)+1);
            const out=new Uint32Array(rows.length),hist=new Uint32Array(maxResidueCount+2);
            hist[0]=phi;
            let mi=0,ma=0,at=start;
            for(let e=0;e<rows.length;e++){
                while(at<ticks[e]){
                    const r=ps[at++]%d,value=D[r]++;
                    hist[value]--;hist[value+1]++;
                    if(!hist[mi])mi++;
                    if(value===ma)ma++;
                }
                // Match the sorted histograms in the same/opposite order.
                let alidx=0,nA=al[0][1],dot=0;
                for(let k=(lower?ma:mi);lower?k>=mi:k<=ma;lower?k--:k++){
                    let nB=hist[k];
                    while(nB){
                        const n=Math.min(nA,nB);
                        dot+=k*al[alidx][0]*n;
                        nB-=n;nA-=n;
                        if(nA===0&&++alidx<al.length)nA=al[alidx][1];
                    }
                }
                if(!Number.isSafeInteger(dot)||dot>=4294967296)throw Error('row overflow');
                out[e]=dot;
            }
            return out;
        }
        const singles=qs.map(q=>profile(q,q-1,true)),pairs=qs.map(()=>[]);
        for(let i=0;i<qs.length;i++)for(let j=0;j<i;j++)
            pairs[i][j]=pairs[j][i]=profile(qs[i]*qs[j],(qs[i]-1)*(qs[j]-1),false);
        for(let e=0;e<rows.length;e++){
            const all=na*(ticks[e]-start);
            const order=qs.map((q,i)=>i).sort((a,b)=>singles[b][e]-singles[a][e]);
            for(let k=0;k<omit.length;k++){
                const used=[];let saving=0;
                for(const i of order){
                    if(omit[k].includes(qs[i]))continue;
                    let delta=singles[i][e];
                    for(const j of used)delta-=pairs[i][j][e];
                    if(delta>0){saving+=delta;used.push(i);}
                }
                totals[k]+=c[e]*BigInt(all-saving);
                if(masks){
                    for(let u=0;u<used.length;u++){
                        const i=used[u];
                        polyS[i]+=c[e]*BigInt(singles[i][e]);
                        for(let v=0;v<u;v++){
                            const j=used[v];
                            polyP[Math.max(i,j)][Math.min(i,j)]+=c[e]*BigInt(pairs[i][j][e]);
                        }
                    }
                }
            }
            gross+=c[e]*BigInt(all);
        }
    }
    if(masks)return {z:cutoff,qs,gross:String(gross),empty:String(totals[0]),
                         single:polyS.map(String),pair:polyP.map((row,i)=>row.slice(0,i).map(String))};
    return multi?[String(gross),totals.map(String)]:[String(gross),String(totals[0])];
}
if(typeof require!=='undefined'&&require.main===module){
    const groups=JSON.parse(require('node:fs').readFileSync(0,'utf8'));
    console.log(pairResidues(groups,...process.argv.slice(2).map(Number)));
}
