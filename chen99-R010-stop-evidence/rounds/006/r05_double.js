// Lower bounds for the two-dimensional integer large-sieve denominator.
// Column k corresponds to the large-sieve parameter Q=2^k.
function doubleSieve(rows, cutoff) {
    const bins=16, maxK=28, scale=1e10;
    const weights=new Float64Array(maxK*bins+1);
    weights[0]=scale;
    const table=[];
    for(let end=0;end<=rows.length;end++) {
        let W=0,I=0;
        const col=new Uint32Array(maxK+1);
        for(let j=0;j<weights.length;j++) {
            W+=weights[j];
            I+=j*weights[j];
            if(j%bins===0) {
                const dot=j*W-I;
                if(!Number.isSafeInteger(dot)) throw Error('unsafe weighted denominator');
                col[j/bins]=Math.max(0,Math.floor((dot/scale)*(69314/bins))-1);
            }
        }
        table.push(col);
        if(end<rows.length) {
            const [p,l]=rows[end];
            const cost=Math.ceil(l*bins*100/69314);
            for(let j=weights.length-cost-1;j>=0;j--)
                weights[j+cost]+=Math.max(0,Math.floor(weights[j]/(p-2))-1);
        }
    }
    const massTop=Number((4010000000000000000n+16383n)/16384n);
    return function cap(d,f,omega,end) {
        if(end<5) return Infinity;
        const small=Math.floor(0.5*(61.8-Math.log2(d))-2.5);
        let best=Infinity;
        for(let k=Math.max(3,small-2);k<=Math.min(maxK,small+2);k++) {
            const denom=table[end][k];
            if(!denom) continue;
            const q=2**k;
            const gross=(massTop/f+((q*q/16384)+2)*(d/f))*(1e5/denom);
            const primePowers=2000000+(Math.ceil(2003000000/d)+1)*2**omega;
            const extras=(q/d+1+primePowers)/16384;
            best=Math.min(best,Math.ceil(gross+extras)+5);
        }
        return best;
    };
}
