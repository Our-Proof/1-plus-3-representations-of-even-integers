// Tighten selected positive pair coefficients on the exact-third-factor portion.
function cPairRefund(cfg,pairs){
    const {z,T,e,pi,right,g,maxb,bstep}=cfg,A=BigInt(cfg.A),B=BigInt(cfg.B),cexact=maxb+Math.floor(maxb/96)+16;
    const flag=new Uint8Array(cexact+1),cp=[];
    for(let p=2;p<=cexact;p++)if(!flag[p]){for(let k=p*p;k<=cexact;k+=p)flag[k]=1;if(p>z)cp.push(p)}
    function ix(arr,x){let l=0,h=arr.length;while(l<h){let m=(l+h)>>1;if(arr[m]<=x)l=m+1;else h=m;}return l;}
    const ps=cp.slice(0,ix(cp,maxb));
    const mesh=[z];while(mesh.at(-1)<maxb){let v=mesh.at(-1);mesh.push(Math.min(maxb,v+Math.floor(v/bstep)));}
    for(const [lo,hi] of g)mesh.push(lo,hi);mesh.sort((a,b)=>a-b);
    const edges=[...new Set(mesh)],rank=edges.map(v=>ix(ps,v)),crank=e.map(x=>ix(cp,x)),emap=new Map(edges.map((x,i)=>[x,i]));
    for(let j=0;j<e.length&&e[j]<=cexact;j++)if(crank[j]!==pi[j]-pi[0])throw Error('nonexact c prefix');
    const L=cfg.layers.map(([u,h,x])=>[BigInt(u),BigInt(h),BigInt(x)]);let raw=0n,rows=0;
    const groups=[];
    for(const [lo,hi,na,pilo] of g){
        const a=emap.get(lo),b=emap.get(hi),cells=new Map(),short=2n*(A-2n),q=1000000n*BigInt(T+2);
        for(let j=1;j<e.length&&e[j]<=cexact;j++){
            if(e[j]<=lo)continue;
            const cl=Math.max(lo,e[j-1]),cr=right[j],low=BigInt(lo+1)*BigInt(cl+1),high=BigInt(hi)*BigInt(cr),nc=pi[j]-(e[j-1]>=lo?pi[j-1]:pilo),ca=ix(cp,cl),cb=crank[j];
            if(cb-ca!==nc)throw Error('c rank mismatch');
            const btop=Math.min(e[j],maxb,Number((B-1n)/low));if(btop<=lo)break;if(nc===0)continue;
            const sub=new Map();
            for(const [u,h,x] of L){
                const bottom=Math.max(lo,Number((short*u-1n)/(q*high))),top=Math.min(btop,Number((B-x)/low));
                if(top<=bottom)break;
                const l=ix(edges,bottom)-1,r=ix(edges,top-1),nb=rank[r]-rank[l];if(!nb)continue;
                const key=l*edges.length+r;sub.set(key,(sub.get(key)||0n)+h);raw+=BigInt(na*nb)*BigInt(nc)*h;rows++;
            }
            if(sub.size)cells.set(j,{ca,cb,nc,rows:[...sub].map(([key,h])=>[Math.floor(key/edges.length),key%edges.length,h])});
        }
        groups.push({a,b,na,cells});
    }
    function root(n){if(n<0||!Number.isSafeInteger(n))throw Error('norm overflow');let k=Math.ceil(Math.sqrt(n));if(k*k<n)k++;return k;}
    function norms(d,phi){
        const f=new Uint32Array(d),res=Uint32Array.from(ps,p=>p%d);let sum=0,pos=0;
        const prefix=rank.map(t=>{for(;pos<t;pos++){let r=res[pos];sum+=2*f[r]+1;f[r]++}return root(phi*sum-t*t)}),dy=[];
        for(let step=1;step<=rank.length;step*=2){const vals=[];for(let l=0;l+step<rank.length;l+=step){f.fill(0);let s=0,n=rank[l+step]-rank[l];for(let x=rank[l];x<rank[l+step];x++){let r=res[x];s+=2*f[r]+1;f[r]++}vals[l/step]=root(phi*s-n*n)}dy.push(vals)}
        return {prefix,dy};
    }
    function variance(t,l,h){let v=0,a=l,b=h,k=0;while(a<b){if(a%2)v+=t.dy[k][a++];if(b%2)v+=t.dy[k][--b];a=Math.floor(a/2);b=Math.floor(b/2);k++}return Math.min(v,t.prefix[l]+t.prefix[h]);}
    function countNorm(p,d,phi,l,h){const f=new Uint32Array(d);let s=0;for(let i=l;i<h;i++){let x=p[i]%d;s+=2*f[x]+1;f[x]++}return root(phi*s-(h-l)*(h-l));}
    const answer=[];
    for(const [q,r] of pairs){
        const D=[[q,q-1],[r,r-1],[q*r,(q-1)*(r-1)]],N=D.map(([d,phi])=>norms(d,phi)),phi=D[2][1],d=D[2][0],cNorm=new Map();
        const gain=[0n,0n,0n,0n];
        function clipped(k,a,b,cv,nc){const denA=r-1,denB=q-1;return [BigInt(nc)*BigInt(a)*BigInt(k)/BigInt(denA),BigInt(nc)*BigInt(b)*BigInt(k)/BigInt(denB)];}
        for(const {a,b,na,cells} of groups){
            const av=D.map(([d,p])=>countNorm(ps,d,p,rank[a],rank[b])),cache=new Map();
            for(const [j,C] of cells){const {ca,cb,nc,rows:entries}=C;let keyC=ca+':'+cb,cv=cNorm.get(keyC);if(cv===undefined){cv=countNorm(cp,d,phi,ca,cb);cNorm.set(keyC,cv)}
                for(const [l,h,w] of entries){
                    const nb=rank[h]-rank[l],all=na*nb,key=l*edges.length+h;let bv=cache.get(key);if(!bv){bv=N.map(t=>variance(t,l,h));cache.set(key,bv)}
                    const lq=Math.max(0,Math.ceil((all-av[0]*bv[0])/(q-1))),lr=Math.max(0,Math.ceil((all-av[1]*bv[1])/(r-1)));
                    const er=av[2]*bv[2];if(!Number.isSafeInteger(all+er))throw Error('old pair bound overflow');
                    const old=BigInt(Math.min(all,Math.floor((all+er)/phi)))*BigInt(nc),an=BigInt(na),bn=BigInt(nb),cn=BigInt(nc),p=BigInt(phi),A=BigInt(av[2]),B=BigInt(bv[2]),C0=BigInt(cv),raw=an*bn*cn;
                    // For fixed a, count b*c; for fixed b, count a*c;
                    // finally full trilinear Fourier with two L2 and one L-infinity.
                    const upper=[old,an*(bn*cn+B*C0)/p, bn*(an*cn+A*C0)/p,(raw+A*B*C0)/p].reduce((x,y)=>x<y?x:y);
                    // The two fixed-factor alternatives above may be relaxed by
                    // moving factor n_a/n_b inside the integer division: still upper.
                    const save=old-upper;gain[0]+=w*(save<cn*BigInt(Math.min(lq,lr))?save:cn*BigInt(Math.min(lq,lr)));
                    for(let i=0;i<3;i++){const [u,v]=clipped(1<<i,lq,lr,cv,nc);gain[i+1]+=w*[save,u,v].reduce((x,y)=>x<y?x:y)}
                }
            }
        }
        answer.push([q,r,gain.map(String)]);
    }
    return {scale:1000000,z,T,rawExact:String(raw),rows,exact:cexact,pairs:answer};
}
if(typeof require!=='undefined'&&require.main===module){const cfg=JSON.parse(require('node:fs').readFileSync(0,'utf8'));console.log(JSON.stringify(cPairRefund(cfg,process.argv.slice(2).map(k=>k.split(',').map(Number)))));}
