// Count rigorously invalid synthetic triples already admitted by the old grid.
// This only gives raw weight; local survivor lower bounds still needed.
function boundarySelected(cfg,splits=4){
    const {z,T,e,pi,right,g,maxb,bstep}=cfg,A=BigInt(cfg.A),B=BigInt(cfg.B),flag=new Uint8Array(maxb+1),ps=[],qs=[];
    for(let p=2;p<=maxb;p++)if(!flag[p]){for(let k=p*p;k<=maxb;k+=p)flag[k]=1;if(p>z)ps.push(p);if(p>5&&p<=89)qs.push(p)}
    function ix(arr,x){let l=0,h=arr.length;while(l<h){let m=(l+h)>>1;if(arr[m]<=x)l=m+1;else h=m;}return l;}
    const mesh=[z];while(mesh.at(-1)<maxb){let x=mesh.at(-1);mesh.push(Math.min(maxb,x+Math.floor(x/bstep)));}
    for(const [lo,hi] of g)mesh.push(lo,hi);mesh.sort((a,b)=>a-b);const edges=[...new Set(mesh)],rank=edges.map(x=>ix(ps,x));
    const layers=cfg.layers.map(([u,h,x])=>[BigInt(u),BigInt(h),BigInt(x)]);
    let raw=0n,bad=0n,subrows=0,rows=[];
    for(const [lo,hi,na,pilo] of g){
        const cut=[lo];for(let i=1;i<=splits;i++)cut.push(lo+Math.floor((hi-lo)*i/splits));
        const sub=[];for(let i=1;i<cut.length;i++){const alo=cut[i-1],ahi=cut[i],n=ix(ps,ahi)-ix(ps,alo);if(n)sub.push([alo,ahi,n,0n]);}
        const short=2n*(A-2n),q=1000000n*BigInt(T+2);
        for(let j=1;j<e.length;j++){
            if(e[j]<=lo)continue;
            const cl=Math.max(lo,e[j-1]),cr=right[j],low=BigInt(lo+1)*BigInt(cl+1),high=BigInt(hi)*BigInt(cr),c=pi[j]-(e[j-1]>=lo?pi[j-1]:pilo),btop=Math.min(e[j],maxb,Number((B-1n)/low));
            if(btop<=lo)break;if(c===0)continue;
            for(const [u,h,x] of layers){
                const bottom=Math.max(lo,Number((short*u-1n)/(q*high))),top=Math.min(btop,Number((B-x)/low));
                if(top<=bottom)break;
                const l=ix(edges,bottom)-1,r=ix(edges,top-1),rn=rank[r]-rank[l];if(!rn)continue;
                const mass=BigInt(c)*h;raw+=BigInt(na*rn)*mass;
                for(const row of sub){const [alo,ahi,n]=row;
                    let b0=Math.max(alo,Number((short*u-1n)/(q*BigInt(ahi)*BigInt(cr))));
                    let b1=cl>=cr?0:Math.min(cr,Number((B-x)/(BigInt(alo+1)*BigInt(cl+1))));
                    if(cr<=alo)b1=0;
                    const left=Math.min(rank[r],Math.max(rank[l],ix(ps,Math.min(edges[r],b0))));
                    const right=Math.max(left,Math.max(rank[l],Math.min(rank[r],ix(ps,Math.max(edges[l],b1)))));
                    const nbad=left-rank[l]+rank[r]-right;
                    if(nbad){row[3]+=mass*BigInt(nbad);bad+=mass*BigInt(n*nbad);subrows++}
                }
            }
        }
        for(const [alo,ahi,n,m] of sub){
            const caps=qs.map(q=>{
                const f=new Uint32Array(q);for(let t=ix(ps,alo),end=ix(ps,ahi);t<end;t++)f[ps[t]%q]++;
                return Math.max(...f);
            });
            // For each fixed (b,c), a appears in exactly one forbidden
            // residue per q. So n−sum_q caps_q, if positive, counts survivors
            // uniformly in every b,c class; nothing probabilistic here.
            if(m>0n)rows.push([alo,ahi,n,String(m),caps]);
        }
    }
    return {scale:1000000,z,T,splits,raw:String(raw),bad:String(bad),subrows,qs,rows};
}
if(typeof require!=='undefined'&&require.main===module)console.log(JSON.stringify(boundarySelected(JSON.parse(require('node:fs').readFileSync(0,'utf8')),Number(process.argv[2]||4))));
