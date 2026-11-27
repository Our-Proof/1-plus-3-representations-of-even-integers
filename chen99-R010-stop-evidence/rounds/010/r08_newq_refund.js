// A taper superlevel set is one broad b interval for each a and c box.
// The true c rank has both a rigorous lower and (clipped) upper endpoint.
function newQRefund(cfg,newQ=[97,101],forced=[11],anchor=0){
    const base=5,maxQ=89,summary=false;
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
        const f=new Uint32Array(d);let sum=0,pos=0;const residues=Uint32Array.from(ps,p=>p%d);
        const prefix=ranks.map(t=>{
            for(;pos<t;pos++){const r=residues[pos];sum+=2*f[r]+1;f[r]++;}
            return root(phi*sum-t*t);
        });
        const dy=[];
        for(let step=1;step<=ranks.length;step*=2){
            const vals=[];
            for(let l=0;l+step<ranks.length;l+=step){
                f.fill(0);let s=0,nn=ranks[l+step]-ranks[l];
                for(let x=ranks[l];x<ranks[l+step];x++){const r=residues[x];s+=2*f[r]+1;f[r]++;}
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
    if(newQ.length!==2)throw Error('pilot expects two new primes');
    const old=qs.filter(q=>!forced.includes(q)),D=[],idx=new Map();
    function add(I,lower){const v=I.slice().sort((a,b)=>a-b),key=v.join(',');if(idx.has(key))return idx.get(key);
        const j=D.length;idx.set(key,j);D.push([v.reduce((a,b)=>a*b,1),v.reduce((a,b)=>a*(b-1),1),lower]);return j;}
    const tests=newQ.map(q=>({one:add([q],true),pair:old.map(r=>add([q,r],false)),tri:anchor?old.filter(r=>r!==anchor).map(r=>add([q,anchor,r],true)):[]}));
    if(anchor&&!old.includes(anchor))throw Error('invalid anchor');
    const cross=add(newQ,false),ns=D.map(([d,phi])=>norms(d,phi)),diags=D.map(()=>0n);let raw=0n,rows=0;
    const plain=[0n,0n,0n],strong=[0n,0n,0n],crossGross=0n;let overlap=0n,overlapStrong=0n;
    for(const {a,b,na,rows:cells} of groups){
        const av=D.map(([d,phi])=>{const fa=new Uint32Array(d);let s=0;for(let t=ranks[a];t<ranks[b];t++){const r=ps[t]%d;s+=2*fa[r]+1;fa[r]++}return root(phi*s-na*na)});
        for(const [l,h,c] of cells){const all=na*(ranks[h]-ranks[l]);raw+=BigInt(all)*c;rows++;
            const V=D.map(([d,phi,lower],i)=>{const er=av[i]*variance(ns[i],l,h);if(!Number.isSafeInteger(all+er))throw Error('dot limit');return lower?Math.max(0,Math.ceil((all-er)/phi)):Math.min(all,Math.floor((all+er)/phi))});
            for(let i=0;i<V.length;i++)diags[i]+=c*BigInt(V[i]);
            const P=tests.map(({one,pair})=>Math.max(0,V[one]-pair.reduce((a,j)=>a+V[j],0)));
            const S=tests.map(({one,pair,tri})=>Math.max(0,V[one]-pair.reduce((a,j)=>a+V[j],0)+tri.reduce((a,j)=>a+V[j],0)));
            // The sets of old-local survivors entering each new forbidden
            // residue may overlap. Their entire joint event is bounded by
            // the unrestricted new pair moment, also valid on virtual c.
            const p=Math.max(P[0],P[1],P[0]+P[1]-V[cross]),s=Math.max(S[0],S[1],S[0]+S[1]-V[cross]);
            if(p>all||s>all)throw Error('invalid refund');
            plain[0]+=c*BigInt(P[0]);plain[1]+=c*BigInt(P[1]);plain[2]+=c*BigInt(p);
            strong[0]+=c*BigInt(S[0]);strong[1]+=c*BigInt(S[1]);strong[2]+=c*BigInt(s);
            overlap+=c*BigInt(P[0]+P[1]-p);overlapStrong+=c*BigInt(S[0]+S[1]-s);
        }
    }
    const detail=tests.map(({one,pair,tri},i)=>({q:newQ[i],single:String(diags[one]),pairs:old.map((r,k)=>[r,String(diags[pair[k]])]),triples:anchor?old.filter(r=>r!==anchor).map((r,k)=>[r,String(diags[tri[k]])]):[]}));
    return {scale:1000000,z,T,rows,gross:String(raw),forced,newQ,anchor,old,detail,cross:String(diags[cross]),plain:plain.map(String),strong:strong.map(String),overlap:String(overlap),overlapStrong:String(overlapStrong)};
}
if(typeof require!=='undefined'&&require.main===module){const cfg=JSON.parse(require('node:fs').readFileSync(0,'utf8'));console.log(JSON.stringify(newQRefund(cfg,[97,101],[11],Number(process.argv[2]||0))));}
