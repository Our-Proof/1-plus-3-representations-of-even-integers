// Count rigorously invalid synthetic triples already admitted by the old grid.
// This only gives raw weight; local survivor lower bounds still needed.
function boundaryMoments(cfg,splits=4){
    const {z,T,e,pi,right,g,maxb,bstep}=cfg,A=BigInt(cfg.A),B=BigInt(cfg.B),flag=new Uint8Array(maxb+1),ps=[],qs=[];
    for(let p=2;p<=maxb;p++)if(!flag[p]){for(let k=p*p;k<=maxb;k+=p)flag[k]=1;if(p>z)ps.push(p);if(p===97||p===101)qs.push(p)}
    function ix(arr,x){let l=0,h=arr.length;while(l<h){let m=(l+h)>>1;if(arr[m]<=x)l=m+1;else h=m;}return l;}
    const mesh=[z];while(mesh.at(-1)<maxb){let x=mesh.at(-1);mesh.push(Math.min(maxb,x+Math.floor(x/bstep)));}
    for(const [lo,hi] of g)mesh.push(lo,hi);mesh.sort((a,b)=>a-b);const edges=[...new Set(mesh)],rank=edges.map(x=>ix(ps,x));
    const layers=cfg.layers.map(([u,h,x])=>[BigInt(u),BigInt(h),BigInt(x)]);
    let raw=0n,bad=0n,subrows=0,groups=[];
    for(const [lo,hi,na,pilo] of g){
        const cut=[lo];for(let i=1;i<=splits;i++)cut.push(lo+Math.floor((hi-lo)*i/splits));
        const sub=[];for(let i=1;i<cut.length;i++){const alo=cut[i-1],ahi=cut[i],n=ix(ps,ahi)-ix(ps,alo);if(n)sub.push({alo,ahi,n,cells:new Map(),gross:0n});}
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
                for(const row of sub){const {alo,ahi,n}=row;
                    let b0=Math.max(alo,Number((short*u-1n)/(q*BigInt(ahi)*BigInt(cr))));
                    let b1=cl>=cr?0:Math.min(cr,Number((B-x)/(BigInt(alo+1)*BigInt(cl+1))));
                    if(cr<=alo)b1=0;
                    // Inner whole mesh cells: discard only b primes whose
                    // whole mesh interval is certainly invalid.
                    const left=Math.min(r,Math.max(l,ix(edges,b0)-1));
                    const right=Math.max(left,Math.max(l,Math.min(r,ix(edges,b1-1))));
                    function debit(i,j){
                        if(rank[j]<=rank[i])return;
                        const w=mass*BigInt(rank[j]-rank[i])*BigInt(n);bad+=w;row.gross+=w;subrows++;
                        const key=i*edges.length+j;row.cells.set(key,(row.cells.get(key)||0n)+mass);
                    }
                    debit(l,left);debit(right,r);
                }
            }
        }
        for(const row of sub){
            if(!row.gross)continue;
            let pre=new Map(),dy=[];
            function add(t,k,v){t.set(k,(t.get(k)||0n)+v);}
            for(const [key,m] of row.cells){
                let l=Math.floor(key/edges.length),h=key%edges.length,k=0;
                add(pre,l,m);add(pre,h,m);
                while(l<h){if(!dy[k])dy[k]=new Map();if(l%2)add(dy[k],l++,m);if(h%2)add(dy[k],--h,m);l=Math.floor(l/2);h=Math.floor(h/2);k++;}
            }
            groups.push({alo:row.alo,ahi:row.ahi,n:row.n,gross:row.gross,pre,dy,upper:[]});
        }
    }
    function root(n){if(n<0||!Number.isSafeInteger(n))throw Error('variance overflow');let k=Math.ceil(Math.sqrt(n));if(k*k<n)k++;return k;}
    function norms(d){
        const phi=d-1,f=new Uint32Array(d),residues=Uint32Array.from(ps,p=>p%d);let sum=0,pos=0;
        const prefix=rank.map(t=>{for(;pos<t;pos++){const q=residues[pos];sum+=2*f[q]+1;f[q]++}return root(phi*sum-t*t)}),dy=[];
        for(let step=1;step<=rank.length;step*=2){const vals=[];for(let l=0;l+step<rank.length;l+=step){f.fill(0);let s=0,nn=rank[l+step]-rank[l];for(let x=rank[l];x<rank[l+step];x++){const r=residues[x];s+=2*f[r]+1;f[r]++}vals[l/step]=root(phi*s-nn*nn)}dy.push(vals)}
        return {prefix,dy};
    }
    for(const q of qs){const n=norms(q),phi=BigInt(q-1),f=new Uint32Array(q);
        for(const group of groups){const {alo,ahi,gross,pre,dy}=group;f.fill(0);let s=0;
            for(let t=ix(ps,alo),end=ix(ps,ahi);t<end;t++){const r=ps[t]%q;s+=2*f[r]+1;f[r]++}
            const av=BigInt(root((q-1)*s-group.n*group.n));let ep=0n,ed=0n;
            for(const [i,m] of pre)ep+=m*BigInt(n.prefix[i]);
            for(let k=0;k<dy.length;k++)for(const [i,m] of dy[k])ed+=m*BigInt(n.dy[k][i]);
            let U=(gross+av*(ep<ed?ep:ed)+phi-1n)/phi;
            if(U>gross)U=gross;group.upper.push(String(U));
        }
    }
    return {scale:1000000,z,T,splits,raw:String(raw),bad:String(bad),subrows,qs,groups:groups.map(({alo,ahi,n,gross,upper})=>[alo,ahi,n,String(gross),upper])};
}
if(typeof require!=='undefined'&&require.main===module)console.log(JSON.stringify(boundaryMoments(JSON.parse(require('node:fs').readFileSync(0,'utf8')),Number(process.argv[2]||4))));
