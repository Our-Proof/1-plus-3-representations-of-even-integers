// A taper superlevel set is one broad b interval for each a and c box.
// The true c rank has both a rigorous lower and (clipped) upper endpoint.
function layers(cfg,base=7,maxQ=89,summary=false,maxStarMod=10000){
    const {z,T,e,pi,right,g,maxb,bstep}=cfg;
    const A=BigInt(cfg.A),B=BigInt(cfg.B),qs=[],ps=[],flag=new Uint8Array(maxb+1);
    for(let p=2;p<=maxb;p++)if(!flag[p]){
        for(let k=p*p;k<=maxb;k+=p)flag[k]=1;
        if(p>z)ps.push(p);
        if(base<p&&p<=maxQ)qs.push(p);
    }
    function ix(arr,x){let l=0,h=arr.length;while(l<h){let m=(l+h)>>1;if(arr[m]<=x)l=m+1;else h=m;}return l;}
    const mesh=[z];
    while(mesh.at(-1)<maxb){const x=mesh.at(-1);mesh.push(Math.min(maxb,x+Math.floor(x/bstep)));}
    for(const [lo,hi] of g){mesh.push(lo,hi);}
    mesh.sort((a,b)=>a-b);
    const edges=[...new Set(mesh)],ranks=edges.map(x=>ix(ps,x));
    const map=new Map(edges.map((x,i)=>[x,i]));
    const L=cfg.layers.map(([u,h,w])=>[BigInt(u),h,BigInt(w)]);
    const groups=g.map(([lo,hi,na,pilo])=>{
        const a=map.get(lo),b=map.get(hi),cells=new Map();
        for(let j=1;j<e.length;j++){
            if(e[j]<=lo)continue;
            const left=Math.max(lo,e[j-1]);
            const low=BigInt(lo+1)*BigInt(left+1),high=BigInt(hi)*BigInt(right[j]);
            const c=pi[j]-(e[j-1]>=lo?pi[j-1]:pilo);
            const btop=Math.min(e[j],maxb,Number((B-1n)/low));
            if(btop<=lo)break;
            if(c===0)continue;
            const short=2n*(A-2n),den=1000000n*BigInt(T+2)*high;
            for(const [u,h,x] of L){
                const bottom=Math.max(lo,Number((short*u-1n)/den));
                const top=Math.min(btop,Number((B-x)/low));
                if(top<=bottom)break;
                const first=ix(edges,bottom)-1,last=ix(edges,top-1);
                if(ranks[last]<=ranks[first])continue;
                const key=first*edges.length+last;
                cells.set(key,(cells.get(key)||0)+c*h);
            }
        }
        const rows=[...cells.entries()].map(([k,c])=>{
            if(!Number.isSafeInteger(c))throw Error('layer mass');
            return [Math.floor(k/edges.length),k%edges.length,BigInt(c)];
        });
        return {a,b,na,rows};
    });
    if(summary){
        let raw=0n;let rows=0;
        for(const {na,rows:cells} of groups)for(const [l,h,mass] of cells){
            rows++;raw+=BigInt(na*(ranks[h]-ranks[l]))*mass;
        }
        return {scale:1000000,rows,z,T,gross:String(raw)};
    }
    function root(n){if(n<0||!Number.isSafeInteger(n))throw Error('variance overflow');let k=Math.ceil(Math.sqrt(n));if(k*k<n)k++;return k;}
    // Every cumulative vector is centred in the phi unit residue classes.
    // Store norms at mesh prefixes and on all simultaneous dyadic mesh blocks.
    function norms(d,phi) {
        const f=new Uint32Array(d);let sum=0,pos=0;
        const prefix=ranks.map(t=>{
            for(;pos<t;pos++){const r=ps[pos]%d;sum+=2*f[r]+1;f[r]++;}
            return root(phi*sum-t*t);
        });
        const dy=[];
        for(let step=1;step<=ranks.length;step*=2){
            const vals=[];
            for(let l=0;l+step<ranks.length;l+=step){
                f.fill(0);let s=0,nn=ranks[l+step]-ranks[l];
                for(let x=ranks[l];x<ranks[l+step];x++){const r=ps[x]%d;s+=2*f[r]+1;f[r]++;}
                vals[l/step]=root(phi*s-nn*nn);
            }
            dy.push(vals);
        }
        return {prefix,dy};
    }
    function variance(table,l,h){
        let value=0,a=l,b=h,k=0;
        while(a<b){
            if(a%2){value+=table.dy[k][a++];}
            if(b%2){value+=table.dy[k][--b];}
            a=Math.floor(a/2);b=Math.floor(b/2);k++;
        }
        return Math.min(value,table.prefix[l]+table.prefix[h]);
    }
    const D=qs.map(q=>[q,q-1]);
    for(let i=0;i<qs.length;i++)for(let j=0;j<i;j++)D.push([qs[i]*qs[j],(qs[i]-1)*(qs[j]-1)]);
    // Triangle debits are allowed only if all three events are selected.
    // Their center is qs[0]. Every subset of k selected events contains
    // at most binom(k-1,2) of these star triangles. Thus their combined
    // indicator is no greater than the degree-two majorant excess.
    const baseD=D.length, tri=[];
    for(let i=1;i<qs.length;i++)for(let j=1;j<i;j++){
        const d=qs[0]*qs[i]*qs[j];
        if(d>maxStarMod)continue;
        tri.push([i,j,D.length,0n]);
        D.push([d,(qs[0]-1)*(qs[i]-1)*(qs[j]-1)]);
    }
    const ns=D.map(([d,phi])=>norms(d,phi));
    const un=qs.map(()=>0n),pa=qs.map(()=>qs.map(()=>0n));let raw=0n,empty=0n,rows=0;
    const pairIdx=qs.map(()=>[]);
    let ii=qs.length;
    for(let i=0;i<qs.length;i++)for(let j=0;j<i;j++)pairIdx[i][j]=pairIdx[j][i]=ii++;
    for(const {a,b,na,rows:cells} of groups){
        const coeff=D.map(([d,phi],k)=>{
            const fa=new Uint32Array(d);let s=0;
            for(let t=ranks[a];t<ranks[b];t++){const r=ps[t]%d;s+=2*fa[r]+1;fa[r]++;}
            const av=root(phi*s-na*na),low=k<qs.length||k>=baseD;
            return cells.map(([l,h,c])=>{
                const all=na*(ranks[h]-ranks[l]);
                const er=av*variance(ns[k],l,h);
                if(!Number.isSafeInteger(all+er))throw Error('dot limit');
                return low?Math.max(0,Math.ceil((all-er)/phi)):Math.min(all,Math.floor((all+er)/phi));
            });
        });
        cells.forEach(([l,h,count],r)=>{
            const all=na*(ranks[h]-ranks[l]),used=[];
            const order=qs.map((_,i)=>i).sort((i,j)=>coeff[j][r]-coeff[i][r]);
            let saving=0;
            for(const i of order){
                let d=coeff[i][r];
                for(const j of used)d-=coeff[pairIdx[i][j]][r];
                if(d<=0)continue;
                un[i]+=count*BigInt(coeff[i][r]);
                for(const j of used)pa[Math.max(i,j)][Math.min(i,j)]+=count*BigInt(coeff[pairIdx[i][j]][r]);
                used.push(i);saving+=d;
            }
            if(used.includes(0))for(const tr of tri){
                const [i,j,k]=tr;
                if(used.includes(i)&&used.includes(j)){
                    tr[3]+=count*BigInt(coeff[k][r]);
                    saving+=coeff[k][r];
                }
            }
            if(saving>all)throw Error('star debit exceeded geometry');
            raw+=count*BigInt(all);empty+=count*BigInt(all-saving);
        });
        rows+=cells.length;
    }
    return {scale:1000000,qs,z,T,rows,empty:String(empty),gross:String(raw),single:un.map(String),pair:pa.map((v,i)=>v.slice(0,i).map(String)),star:tri.map(([i,j,k,v])=>[qs[0],qs[i],qs[j],String(v)])};
}
if(typeof require!=='undefined'&&require.main===module){const cfg=JSON.parse(require('node:fs').readFileSync(0,'utf8'));console.log(JSON.stringify(layers(cfg,...process.argv.slice(2).map(Number))));}
