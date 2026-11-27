// One deterministic representative exact-c rectangle; recover old choices by a
// prefix of the old greedy order and a sufficient omission criterion only.
function representative(cfg,weightsExact=4249383712331820328000n){
    const {z,T,e,pi,right,g,maxb,bstep}=cfg,A=BigInt(cfg.A),B=BigInt(cfg.B),cexact=maxb+Math.floor(maxb/96)+16,flag=new Uint8Array(cexact+1),cp=[],qs=[];
    for(let p=2;p<=cexact;p++)if(!flag[p]){for(let k=p*p;k<=cexact;k+=p)flag[k]=1;if(p>z)cp.push(p);if(p>5&&p<=89)qs.push(p)}
    function ix(arr,x){let l=0,h=arr.length;while(l<h){let m=(l+h)>>1;if(arr[m]<=x)l=m+1;else h=m;}return l;}
    const ps=cp.slice(0,ix(cp,maxb));
    const mesh=[z];while(mesh.at(-1)<maxb){const x=mesh.at(-1);mesh.push(Math.min(maxb,x+Math.floor(x/bstep)));}
    for(const [lo,hi] of g)mesh.push(lo,hi);mesh.sort((a,b)=>a-b);const edges=[...new Set(mesh)],ranks=edges.map(x=>ix(ps,x)),map=new Map(edges.map((v,i)=>[v,i]));
    const L=cfg.layers.map(([u,h,x])=>[BigInt(u),BigInt(h),BigInt(x)]),target=(weightsExact+1n)/2n;
    let cum=0n,chosen=null;
    function each(gbox,exactOnly,fn){const [lo,hi,na,pilo]=gbox,short=2n*(A-2n),den=1000000n*BigInt(T+2);
        for(let j=1;j<e.length;j++){
            if(exactOnly&&e[j]>cexact)break;if(e[j]<=lo)continue;
            const cl=Math.max(lo,e[j-1]),cr=right[j],low=BigInt(lo+1)*BigInt(cl+1),high=BigInt(hi)*BigInt(cr),nc=pi[j]-(e[j-1]>=lo?pi[j-1]:pilo),btop=Math.min(e[j],maxb,Number((B-1n)/low));
            if(btop<=lo)break;if(nc===0)continue;
            for(const [u,h,x] of L){
                const bottom=Math.max(lo,Number((short*u-1n)/(den*high))),top=Math.min(btop,Number((B-x)/low));if(top<=bottom)break;
                const l=ix(edges,bottom)-1,r=ix(edges,top-1),nb=ranks[r]-ranks[l];if(!nb)continue;
                fn({gbox,j,cl,cr,nc,u,h,x,l,r,nb,na});
            }
        }
    }
    for(const gbox of g)each(gbox,true,R=>{let w=BigInt(R.na*R.nb)*BigInt(R.nc)*R.h;cum+=w;if(chosen===null&&cum>=target)chosen={...R,end:cum,start:cum-w};});
    if(cum!==weightsExact||!chosen)throw Error('exact mass mismatch');
    const {gbox,j,cl,cr,nc,u,h,x,l,r,nb,na}=chosen,[alo,ahi]=gbox,all=na*nb;
    if(ix(cp,e[j])-ix(cp,cl)!==nc)throw Error('exact c count mismatch');
    let whole=0n;each(gbox,false,R=>{if(R.l===l&&R.r===r)whole+=BigInt(R.nc)*R.h});
    function root(x){if(x<0||!Number.isSafeInteger(x))throw Error('norm');let n=Math.ceil(Math.sqrt(x));if(n*n<x)n++;return n;}
    const pieces=[];let ll=l,hh=r,k=0;while(ll<hh){let step=2**k;if(ll%2){pieces.push([ll*step,(ll+1)*step]);ll++}if(hh%2){hh--;pieces.push([hh*step,(hh+1)*step]);}ll=Math.floor(ll/2);hh=Math.floor(hh/2);k++;}
    function norm(d,phi,a,b){const f=new Uint32Array(d);let s=0;for(let i=a;i<b;i++){let q=ps[i]%d;s+=2*f[q]+1;f[q]++}return root(phi*s-(b-a)*(b-a));}
    const memo=new Map();
    function evalMod(I,lower){let key=I.slice().sort((a,b)=>a-b).join(',');if(memo.has(key))return memo.get(key);
        const d=I.reduce((a,b)=>a*b,1),phi=I.reduce((a,b)=>a*(b-1),1),a=norm(d,phi,ix(ps,alo),ix(ps,ahi)),bp=norm(d,phi,0,ranks[l])+norm(d,phi,0,ranks[r]),bd=pieces.reduce((s,[l,h])=>s+norm(d,phi,ranks[l],ranks[h]),0),b=Math.min(bp,bd),er=a*b;if(!Number.isSafeInteger(all+er))throw Error('dot overflow');
        const v=lower?Math.max(0,Math.ceil((all-er)/phi)):Math.min(all,Math.floor((all+er)/phi));memo.set(key,v);return v;
    }
    const low=new Map(qs.map(q=>[q,evalMod([q],true)])),order=qs.slice().sort((a,b)=>low.get(b)-low.get(a));
    const newQ=[97,101],newLow=newQ.map(q=>evalMod([q],true)),cross=evalMod(newQ,false);
    const pair=(q,r)=>evalMod([q,r],false),results=[];
    function extraCost(set){const old=set.filter(q=>q!==11);return newQ.map((q,i)=>newLow[i]-old.reduce((a,r)=>a+pair(q,r),0));}
    const best=v=>Math.max(0,v[0],v[1],v[0]+v[1]-cross);
    for(const K of [4,6,8]){
        let selected=[],omitted=[],possible=[];
        for(const q of order.slice(0,K)){if(low.get(q)-selected.reduce((a,r)=>a+pair(q,r),0)>0)selected.push(q);else omitted.push(q)}
        for(const q of order.slice(K)){if(low.get(q)<=selected.reduce((a,r)=>a+pair(q,r),0))omitted.push(q);else possible.push(q)}
        const lower=extraCost([...selected,...possible]),upper=extraCost(selected);
        results.push({K,selected,omitted,unknown:possible,deltaLower:lower,deltaUpper:upper,jointLower:best(lower),jointUpper:best(upper),numberOfModuli:memo.size});
    }
    const oldAll=extraCost(qs);
    return {scale:1000000,z,T,exactWeight:String(weightsExact),medianBefore:String(chosen.start),medianAfter:String(chosen.end),a:[alo,ahi,na],b:[edges[l],edges[r],nb],c:[cl,e[j],nc],layer:[String(u),String(h),String(x)],all,oldCoalescedMass:String(whole),oldSingles:qs.map(q=>[q,low.get(q)]),order,newQ,newLow,cross,allOldDelta:oldAll,allOldBest:best(oldAll),results};
}
if(typeof require!=='undefined'&&require.main===module)console.log(JSON.stringify(representative(JSON.parse(require('node:fs').readFileSync(0,'utf8')))));
