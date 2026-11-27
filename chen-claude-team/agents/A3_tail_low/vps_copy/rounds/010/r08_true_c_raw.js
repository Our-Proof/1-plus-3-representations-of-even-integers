// Count rigorously invalid synthetic triples already admitted by the old grid.
// This only gives raw weight; local survivor lower bounds still needed.
function cSplit(cfg){
    const {z,T,e,pi,right,g,maxb,bstep}=cfg,A=BigInt(cfg.A),B=BigInt(cfg.B),flag=new Uint8Array(maxb+1),ps=[];
    for(let p=2;p<=maxb;p++)if(!flag[p]){for(let k=p*p;k<=maxb;k+=p)flag[k]=1;if(p>z)ps.push(p)}
    function ix(arr,x){let l=0,h=arr.length;while(l<h){let m=(l+h)>>1;if(arr[m]<=x)l=m+1;else h=m;}return l;}
    const mesh=[z];while(mesh.at(-1)<maxb){let x=mesh.at(-1);mesh.push(Math.min(maxb,x+Math.floor(x/bstep)));}
    for(const [lo,hi] of g)mesh.push(lo,hi);mesh.sort((a,b)=>a-b);const edges=[...new Set(mesh)],rank=edges.map(x=>ix(ps,x));
    const layers=cfg.layers.map(([u,h,x])=>[BigInt(u),BigInt(h),BigInt(x)]);
    const exact=maxb+Math.floor(maxb/96)+16;
    let raw=0n,trueC=0n,bins=0,exactBins=0;
    for(const [lo,hi,na,pilo] of g){
        const short=2n*(A-2n),q=1000000n*BigInt(T+2);
        for(let j=1;j<e.length;j++){
            if(e[j]<=lo)continue;
            const cl=Math.max(lo,e[j-1]),cr=right[j],low=BigInt(lo+1)*BigInt(cl+1),high=BigInt(hi)*BigInt(cr),c=pi[j]-(e[j-1]>=lo?pi[j-1]:pilo),btop=Math.min(e[j],maxb,Number((B-1n)/low));
            if(btop<=lo)break;if(c===0)continue;
            for(const [u,h,x] of layers){
                const bottom=Math.max(lo,Number((short*u-1n)/(q*high))),top=Math.min(btop,Number((B-x)/low));
                if(top<=bottom)break;
                const l=ix(edges,bottom)-1,r=ix(edges,top-1),rn=rank[r]-rank[l];if(!rn)continue;
                const m=BigInt(na*rn)*BigInt(c)*h;raw+=m;bins++;
                if(e[j]<=exact){trueC+=m;exactBins++}
            }
        }
    }
    return {scale:1000000,z,T,exact,raw:String(raw),trueC:String(trueC),bins,exactBins};
}
if(typeof require!=='undefined'&&require.main===module)console.log(JSON.stringify(cSplit(JSON.parse(require('node:fs').readFileSync(0,'utf8')))));
