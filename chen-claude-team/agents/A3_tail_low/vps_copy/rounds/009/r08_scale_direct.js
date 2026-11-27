// Count a,b in disjoint prime intervals. For each true c the forbidden
// products form a residue permutation. The third-prime mass keeps the taper.
function directPoly(config, primeBase=7, maxQ=89) {
    const {ae,be,ce,cu,cl,logcuts,z,T}=config;
    const A=BigInt(config.A),B=BigInt(config.B);
    const max=be.at(-1),comp=new Uint8Array(max+1),ps=[],qs=[];
    for(let p=2;p<=max;p++)if(!comp[p]){
        for(let n=p*p;n<=max;n+=p)comp[n]=1;
        ps.push(p);
        if(primeBase<p&&p<=maxQ)qs.push(p);
    }
    function upperIndex(arr,val){
        let a=0,b=arr.length;
        while(a<b){const m=(a+b)>>1;if(arr[m]<=val)a=m+1;else b=m;}
        return a;
    }
    const piMax=ps.length;
    function pi(x,lower){
        if(x<=max)return upperIndex(ps,x);
        const j=upperIndex(ce,x-1);
        if(j>=ce.length)throw Error('third-prime endpoint beyond certificate');
        if(!lower)return cu[j];
        if(x===ce[j])return Math.max(piMax,cl[j]);
        return j===1?piMax:Math.max(piMax,cl[j-1]);
    }
    const ai=ae.map(v=>upperIndex(ps,v)),bi=be.map(v=>upperIndex(ps,v));
    const shortLevels=64,shortStep=1000000/shortLevels;
    const cuts=logcuts.map(([m,c])=>[BigInt(m),c]);
    const cells=[];
    for(let i=0;i+1<ae.length;i++){
        const alo=ae[i],ahi=ae[i+1];
        for(let j=0;j+1<be.length;j++){
            const blo=be[j],bhi=be[j+1];
            if(blo<alo)continue;
            const low=BigInt(alo+1)*BigInt(blo+1),high=BigInt(ahi)*BigInt(bhi);
            const last=Number((B-1n)/low);
            if(last<=blo)break;
            const n=pi(last,false)-bi[j],top=pi(last,true);
            if(n<=0)continue;
            let mass=1000000*n;
            const short=2n*(A-2n),den=BigInt(shortLevels*(T+2))*high;
            for(let l=1;l<shortLevels;l++){
                const stop=Math.min(last,Number(short*BigInt(shortLevels-l)/den));
                if(stop<=blo)break;
                mass-=shortStep*Math.max(0,pi(stop,true)-bi[j]);
            }
            let previous=1000000;
            for(const [m,value] of cuts){
                const prior=Math.max(blo,Number((m-1n)/low));
                if(prior>=last)break;
                mass-=(previous-value)*Math.max(0,top-pi(prior,false));
                previous=value;
            }
            if(!Number.isSafeInteger(mass)||mass<0)throw Error('weight overflow');
            cells.push([i,j,BigInt(mass)]);
        }
    }
    function histogram(d,phi,ix){
        return ix.slice(0,-1).map((start,k)=>{
            const f=new Uint32Array(d);
            for(let x=start;x<ix[k+1];x++)f[ps[x]%d]++;
            const levels=new Map();
            for(const n of f)levels.set(n,(levels.get(n)||0)+1);
            levels.set(0,(levels.get(0)||0)-(d-phi));
            return [...levels].filter(x=>x[1]>0).sort((a,b)=>a[0]-b[0]);
        });
    }
    function dots(d,phi,lower){
        const aa=histogram(d,phi,ai),bb=histogram(d,phi,bi),result=new Uint32Array(cells.length);
        for(let k=0;k<cells.length;k++){
            const [a,b]=cells[k],ar=aa[a],br=bb[b];
            let i=0,j=lower?br.length-1:0,ni=ar[0][1],nj=br[j][1],total=0;
            while(i<ar.length){
                const n=Math.min(ni,nj);
                total+=n*ar[i][0]*br[j][0];
                ni-=n;nj-=n;
                if(!ni&&++i<ar.length)ni=ar[i][1];
                if(!nj){j+=lower?-1:1;if(j>=0&&j<br.length)nj=br[j][1];}
            }
            if(!Number.isSafeInteger(total)||total>=4294967296)throw Error('residue overflow');
            result[k]=total;
        }
        return result;
    }
    const singles=qs.map(q=>dots(q,q-1,true)), pairs=qs.map(()=>[]);
    for(let i=0;i<qs.length;i++)for(let j=0;j<i;j++)pairs[i][j]=pairs[j][i]=dots(qs[i]*qs[j],(qs[i]-1)*(qs[j]-1),false);
    const S=qs.map(()=>0n),P=qs.map(()=>qs.map(()=>0n));let gross=0n,empty=0n;
    cells.forEach(([a,b,mass],k)=>{
        const all=(ai[a+1]-ai[a])*(bi[b+1]-bi[b]),used=[];
        const order=qs.map((_,i)=>i).sort((i,j)=>singles[j][k]-singles[i][k]);
        let saving=0;
        for(const i of order){
            let delta=singles[i][k];
            for(const j of used)delta-=pairs[i][j][k];
            if(delta<=0)continue;
            S[i]+=mass*BigInt(singles[i][k]);
            for(const j of used)P[Math.max(i,j)][Math.min(i,j)]+=mass*BigInt(pairs[i][j][k]);
            used.push(i);saving+=delta;
        }
        empty+=mass*BigInt(all-saving);gross+=mass*BigInt(all);
    });
    return {scale:1000000,qs,z,T,cells:cells.length,empty:String(empty),gross:String(gross),single:S.map(String),pair:P.map((r,i)=>r.slice(0,i).map(String))};
}
if(typeof require!=='undefined'&&require.main===module){
    const cfg=JSON.parse(require('node:fs').readFileSync(0,'utf8'));
    console.log(JSON.stringify(directPoly(cfg,...process.argv.slice(2).map(Number))));
}
