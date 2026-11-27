// A taper superlevel set is one broad b interval for each a and c box.
// The true c rank has both a rigorous lower and (clipped) upper endpoint.
function compressed(cfg,base=7,maxQ=89,summary=false,starmax=10000){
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
    // Decompose each b interval once; aggregate its layer mass on each
    // dyadic block and both endpoints.  For a fixed residue modulus the
    // sum of triangle-inequality bounds can be obtained by sparse dot products.
    // All masses are scaled positive integers, so regrouping is exact.
    let gross=0n,rows=0;
    const agg=groups.map(({a,b,na,rows:cells})=>{
        let dy=[],pre=new Map();
        function add(t,k,v){t.set(k,(t.get(k)||0n)+v);}
        for(const [l,h,m] of cells){
            rows++;gross+=BigInt(na*(ranks[h]-ranks[l]))*m;
            add(pre,l,m);add(pre,h,m);
            let x=l,y=h,k=0;
            while(x<y){
                if(!dy[k])dy[k]=new Map();
                if(x%2)add(dy[k],x++,m);
                if(y%2)add(dy[k],--y,m);
                x=Math.floor(x/2);y=Math.floor(y/2);k++;
            }
        }
        return {a,b,na,pre,dy};
    });
    const un=qs.map(()=>0n),pa=qs.map(()=>qs.map(()=>0n)),star=[];
    function intervalBound(d,phi){
        const n=norms(d,phi),f=new Uint32Array(d);let er=0n;
        for(const {a,b,na,pre,dy} of agg){
            f.fill(0);let s=0;
            for(let t=ranks[a];t<ranks[b];t++){const r=ps[t]%d;s+=2*f[r]+1;f[r]++;}
            const av=BigInt(root(phi*s-na*na));
            let ep=0n,ed=0n;
            for(const [i,m] of pre)ep+=m*BigInt(n.prefix[i]);
            for(let k=0;k<dy.length;k++)for(const [i,m] of dy[k])ed+=m*BigInt(n.dy[k][i]);
            er+=av*(ep<ed?ep:ed);
        }
        // Numerators have a common exact denominator phi.  The original
        // per-cell integer ceil/floor can be omitted when summing lower/upper
        // bounds as real quantities (it only makes these bounds weaker).
        return {lower:er>=gross?0n:(gross-er)/BigInt(phi),upper:(gross+er+BigInt(phi)-1n)/BigInt(phi),error:er};
    }
    for(let i=0;i<qs.length;i++)un[i]=intervalBound(qs[i],qs[i]-1).lower;
    for(let i=0;i<qs.length;i++)for(let j=0;j<i;j++)pa[i][j]=intervalBound(qs[i]*qs[j],(qs[i]-1)*(qs[j]-1)).upper;
    for(let i=1;i<qs.length;i++)for(let j=1;j<i;j++){
        const d=qs[0]*qs[i]*qs[j];if(d>starmax)continue;
        star.push([qs[0],qs[i],qs[j],String(intervalBound(d,(qs[0]-1)*(qs[i]-1)*(qs[j]-1)).lower)]);
    }
    let empty=gross-un.reduce((x,y)=>x+y,0n)+pa.flat().reduce((x,y)=>x+y,0n)-star.reduce((x,y)=>x+BigInt(y[3]),0n);
    if(empty<0n)throw Error('negative empty cap');
    return {scale:1000000,qs,z,T,rows,empty:String(empty),gross:String(gross),single:un.map(String),pair:pa.map((v,i)=>v.slice(0,i).map(String)),star};
}
if(typeof require!=='undefined'&&require.main===module){const cfg=JSON.parse(require('node:fs').readFileSync(0,'utf8'));console.log(JSON.stringify(compressed(cfg,...process.argv.slice(2).map(Number))));}
