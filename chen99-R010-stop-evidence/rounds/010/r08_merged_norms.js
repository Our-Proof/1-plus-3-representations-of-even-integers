// A taper superlevel set is one broad b interval for each a and c box.
// The true c rank has both a rigorous lower and (clipped) upper endpoint.
function mergeTrial(cfg,pairs=[[29,31],[23,29],[7,11],[11,13],[17,19]]){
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
    function merged(d,phi){
        const res=Uint32Array.from(ps,p=>p%d),table=[];
        for(let step=1;step<ranks.length;step*=2){const levels=[];
            for(let len=2;len<=4;len++){
                const vals=[],f=new Uint32Array(d);let s=0;
                if(len*step>=ranks.length){levels[len]=vals;continue;}
                function add(i){const r=res[i];s+=2*f[r]+1;f[r]++}function del(i){const r=res[i];s-=2*f[r]-1;f[r]--}
                for(let i=ranks[0];i<ranks[len*step];i++)add(i);
                for(let l=0;(l+len)*step<ranks.length;l++){
                    const t=ranks[(l+len)*step]-ranks[l*step];vals[l]=root(phi*s-t*t);
                    if((l+len+1)*step>=ranks.length)break;
                    for(let i=ranks[l*step];i<ranks[(l+1)*step];i++)del(i);
                    for(let i=ranks[(l+len)*step];i<ranks[(l+len+1)*step];i++)add(i);
                }levels[len]=vals;
            }table.push(levels);
        }return table;
    }
    function sharper(t,m,l,h){let v=variance(t,l,h);
        for(let k=Math.max(0,Math.floor(Math.log2(Math.max(1,h-l)))-3);k<m.length;k++){
            const step=2**k,a=Math.ceil(l/step),b=Math.floor(h/step),n=b-a;
            if(n<2)break;if(n>4)continue;
            const center=m[k][n][a];if(center===undefined)throw Error('merged lookup');
            const alt=center+variance(t,l,a*step)+variance(t,b*step,h);if(alt<v)v=alt;
        }return v;
    }
    const qs2=[...new Set(pairs.flat())],out=[],singles=[];let raw=0n,rows=0;
    for(const {na,rows:cells} of groups)for(const [l,h,c] of cells){raw+=BigInt(na*(ranks[h]-ranks[l]))*c;rows++}
    for(const q of qs2){
        const t=norms(q,q-1),m=merged(q,q-1);let gain=0n,M=0n;
        for(const {a,b,na,rows:cells} of groups){const f=new Uint32Array(q);let s=0;for(let i=ranks[a];i<ranks[b];i++){let r=ps[i]%q;s+=2*f[r]+1;f[r]++}const av=root((q-1)*s-na*na);
            for(const [l,h,c] of cells){const all=na*(ranks[h]-ranks[l]),old=Math.max(0,Math.ceil((all-av*variance(t,l,h))/(q-1))),nw=Math.max(0,Math.ceil((all-av*sharper(t,m,l,h))/(q-1)));M+=c*BigInt(old);gain+=c*BigInt(Math.min(nw-old,old));}
        }singles.push([q,String(M),String(gain)]);
    }
    for(const [q,r] of pairs){const d=q*r,phi=(q-1)*(r-1),D=[[q,q-1],[r,r-1],[d,phi]],N=D.map(([d,phi])=>norms(d,phi)),M=merged(d,phi);let gains=[0n,0n,0n,0n];
        for(const {a,b,na,rows:cells} of groups){const av=D.map(([d,phi])=>{let f=new Uint32Array(d),s=0;for(let i=ranks[a];i<ranks[b];i++){let r=ps[i]%d;s+=2*f[r]+1;f[r]++}return root(phi*s-na*na)});
            for(const [l,h,c] of cells){const all=na*(ranks[h]-ranks[l]),v=N.map(t=>variance(t,l,h)),nv=sharper(N[2],M,l,h),old=Math.min(all,Math.floor((all+av[2]*v[2])/phi)),nw=Math.min(all,Math.floor((all+av[2]*nv)/phi)),gain=old-nw,lq=Math.max(0,Math.ceil((all-av[0]*v[0])/(q-1))),lr=Math.max(0,Math.ceil((all-av[1]*v[1])/(r-1)));
                gains[0]+=c*BigInt(Math.min(gain,lq,lr));for(let k=1;k<=4;k*=2)gains[1+Math.log2(k)]+=c*BigInt(Math.min(gain,Math.floor(k*lq/(r-1)),Math.floor(k*lr/(q-1))));
            }
        }out.push([q,r,gains.map(String)]);
    }
    return {scale:1000000,z,T,rows,gross:String(raw),singles,pairs:out};
}
if(typeof require!=='undefined'&&require.main===module)console.log(JSON.stringify(mergeTrial(JSON.parse(require('node:fs').readFileSync(0,'utf8')),process.argv.slice(2).map(x=>x.split(',').map(Number)))));
