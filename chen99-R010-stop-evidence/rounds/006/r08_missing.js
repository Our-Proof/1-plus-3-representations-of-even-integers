// Recompute the omitted-base-factor upper bound. Each residue row records
// its largest and smallest forbidden-class counts, and hence the opposite
// extrema of the surviving counts. Only true primes in (40000,t] enter.
function missingBound(input,base=17,W=5,maxQ=89) {
    const edges=input.map(x=>x[0]),weights=input.map(x=>BigInt(x[1]));
    const flags=new Uint8Array(edges.at(-1)+1),pp=[],aux=[];
    let modulus=1n;
    for(let p=2;p<flags.length;p++)if(!flags[p]){
        for(let j=p*p;j<flags.length;j+=p)flags[j]=1;
        if(p<=base&&p!==W)modulus*=BigInt(p);
        if(base<p&&p<=maxQ)aux.push(p);
        if(p>40000)pp.push(p);
    }
    function integrate(d,lo) {
        const rows=new Uint32Array(d),bins=new Uint32Array(W*d),mi=new Uint32Array(d),ma=new Uint32Array(d);
        const hist=new Uint32Array(pp.length+1);
        let pos=0,low=0,high=0,v=0n;
        if(lo)hist[0]=d-1;
        for(let i=0;i<edges.length;i++){
            while(pos<pp.length&&pp[pos]<=edges[i]){
                const p=pp[pos++],r=p%d,k=r*W+p%W,previous=rows[r]-ma[r];
                ++rows[r];
                ma[r]=Math.max(ma[r],++bins[k]);
                if(bins[k]===mi[r]+1){
                    let least=bins[r*W+1];
                    for(let a=2;a<W;a++)least=Math.min(least,bins[r*W+a]);
                    mi[r]=least;
                }
                high=Math.max(high,rows[r]-mi[r]);
                if(lo){hist[previous]--;hist[rows[r]-ma[r]]++;while(!hist[low])low++;}
            }
            v+=BigInt(lo?low:high)*weights[i];
        }
        return v;
    }
    const whole=integrate(1,false);
    const singles=aux.map(q=>integrate(q,true)),pairs=aux.map(()=>[]);
    for(let j=0;j<aux.length;j++)for(let i=0;i<j;i++)pairs[j][i]=integrate(aux[j]*aux[i],false);
    const A=4000000000000000000n, B=4010000000000000000n;
    let masks=0;
    const maxima={};
    function walk(k,prod,F){
        if(B/prod===(A-1n)/prod)return;
        if(k<aux.length){walk(k+1,prod,F);F.push(k);walk(k+1,prod*BigInt(aux[k]),F);F.pop();return;}
        masks++;
        const excluded=new Set(F),active=[];
        let value=whole,upper=whole;
        for(let j=0;j<aux.length;j++)if(!excluded.has(j)){
            value-=singles[j];
            for(const i of active)value+=pairs[j][i];
            if(value<upper)upper=value;
            active.push(j);
        }
        const key=F.length?aux[F[0]]:0;
        if(!maxima[key]||upper>BigInt(maxima[key][0]))maxima[key]=[String(upper),F.map(i=>aux[i])];
    }
    walk(0,modulus,[]);
    return {masks,whole:String(whole),maxima};
}
if(typeof require!=='undefined' && require.main===module){
    const e=JSON.parse(require('node:fs').readFileSync(0,'utf8'));
    console.log(JSON.stringify(missingBound(e,...process.argv.slice(2).map(Number))));
}
