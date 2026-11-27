// Exact enumeration of signed, rough complements with a large number of
// prime factors. Quantities involving the target or the prefix product are BigInt.
function highOmega(k,upperText,cutoff=31) {
    const upper=BigInt(upperText), F=118098, primes=[];
    const lower=4000000000000000000n-160000000n, width=157000000n;
    function prime(n) {
        if (n<2) return false;
        for (let d=2;d*d<=n;++d) if (n%d===0) return false;
        return true;
    }
    let first=cutoff+1;
    while (!prime(first)) ++first;
    const maxT=Number(upper/(BigInt(first)**BigInt(k-1)));
    if (maxT>20000000 || maxT<1) throw Error('residual table outside supported range');
    const spf=new Uint16Array(maxT+1);
    for (let p=2;p*p<=maxT;++p) if (!spf[p])
        for (let j=p*p;j<=maxT;j+=p) if (!spf[j]) spf[j]=p;
    for (let p=first;BigInt(p)*BigInt(p)*BigInt(first)**BigInt(k-2)<=upper;++p)
        if (prime(p)) primes.push(p);
    function inverse(a) {
        let x=a, y=F, u=1, v=0;
        while (y) {
            const q=Math.floor(x/y);
            [x,y]=[y,x-q*y]; [u,v]=[v,u-q*v];
        }
        if (x!==1) throw Error('nonunit prefix');
        return (u%F+F)%F;
    }
    const big=primes.map(BigInt), inv=primes.map(inverse);
    const power=Array.from({length:k+1},(_,h)=>big.map(p=>p**BigInt(h)));
    const out=[[],[]];
    let nodes=0,leaves=0;
    function enter(cap,begin,left,invPrefix) {
        ++nodes;
        for (let i=begin;i<primes.length && power[left][i]<=cap;++i) {
            const remain=cap/big[i], invNew=invPrefix*inv[i]%F;
            ++leaves;
            const last=primes[i], top=Number(remain);
            for (let side=0;side<2;++side) {
                let t=side?F-invNew:invNew;
                if (t<last) t+=Math.ceil((last-t)/F)*F;
                for (;t<=top;t+=F) {
                    if (spf[t] && spf[t]<last) continue;
                    // Compute s only for a surviving t. Recovering it from a
                    // floored cap is ambiguous, so use the prefix prime indices.
                    const s=stack.reduce((v,index)=>v*big[index],big[i]);
                    const q=s*BigInt(t);
                    if (q>=lower) out[side].push(q);
                }
            }
        }
    }
    // Thread the selected indices explicitly without multiplying target-sized
    // prefixes in the inner loop.
    const stack=[];
    function scan(cap,begin,left,invPrefix) {
        if (left===2) {enter(cap,begin,left,invPrefix);return;}
        ++nodes;
        for (let i=begin;i<primes.length && power[left][i]<=cap;++i) {
            stack.push(i);
            scan(cap/big[i],i,left-1,invPrefix*inv[i]%F);
            stack.pop();
        }
    }
    scan(upper,0,k,1);
    const summary=out.map((xs,side)=>{
        xs.sort((a,b)=>a<b?-1:a>b?1:0);
        let l=0,peak=0,worst=[];
        for (let i=0;i<xs.length;++i) {
            if (i && xs[i]===xs[i-1]) throw Error('duplicate product');
            if (xs[i]%BigInt(F)!==BigInt(side?F-1:1) || xs[i]>upper) throw Error('bad product');
            while (xs[i]-xs[l]>width) ++l;
            if (i-l+1>peak) {peak=i-l+1;worst=[xs[l].toString(),xs[i].toString()];}
        }
        return {sign:side?-1:1,count:xs.length,peak,worst};
    });
    return {k,upper:upper.toString(),cutoff,maxT,nodes,leaves,summary};
}
if (typeof module!=='undefined' && typeof require!=='undefined' && require.main===module) {
    console.log(JSON.stringify(highOmega(Number(process.argv[2]),process.argv[3],Number(process.argv[4]||31))));
}
