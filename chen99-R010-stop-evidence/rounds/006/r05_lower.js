// Replay integer lower bounds in units of 16384 witnesses.
// The raw constants are enclosed outward before conversion to binary64.
function replay(primeBound, extra, cutoff = 40000, smooth = false, anchor = 1) {
    const scale = 16384n;
    const mass = smooth ? (4000000000000000000n - 2n)*101n/(102n*43n) : 95650000000000000n;
    const top = 4010000000000000000n;
    const up = n => Number((n + scale - 1n) / scale);
    const jlo = Number(mass / scale), jhi = up(mass);
    const xmax = up(top), bt = up(20n * top);
    const sieved = Array(cutoff + 1).fill(false);
    const ps = [];
    for (let p = 2; p <= cutoff; ++p) {
        if (sieved[p]) continue;
        for (let i = p*p; i <= cutoff; i += p) sieved[i] = true;
        if (p > primeBound && p !== extra) ps.push(p);
    }
    const eps = [];
    for (let k = 0; k <= 53; ++k)
        eps[k] = smooth ? up(550000000n + 90000000n*BigInt(k)) : up(4010000000n + 336840000n * BigInt(k));
    function visit(d, f, end, lower, omega) {
        // d is odd. Away from d=1, a one-sided binade lookup is exact.
        let bits = 0;
        if (d > 1) {
            bits = Math.floor(Math.log2(d));
            while (2**bits < d) ++bits;
            while (2**(bits-1) >= d) --bits;
        }
        const log10 = 420-7*bits;
        let value;
        if (lower) {
            value = Math.floor(jlo/f)-eps[bits]-1;
        } else {
            value = Math.min(Math.ceil(jhi/f)+eps[bits]+1, Math.ceil(xmax/d)+1);
            if (log10 > 0)
                {
                const extraPowers = smooth ? Math.ceil((2000000 + (Math.ceil(2003000000/d)+1)*2**omega)/Number(scale))+1 : 0;
                value = Math.min(value, Math.ceil(bt/(f*log10))+1+extraPowers);
            }
        }
        for (let i = 0; i < end; ++i) {
            if (lower && value <= 0) return 0;
            const p = ps[i];
            if (!lower && f > jhi / (eps[0]*(p-1))) break;
            const nextD = d*p, nextF = f*(p-1);
            if (!Number.isSafeInteger(nextD) || !Number.isSafeInteger(nextF))
                throw Error('unsafe modulus');
            if (!lower && jlo/nextF <= eps[Math.ceil(Math.log2(nextD))]-1) break;
            value -= visit(nextD, nextF, i, !lower, omega+1);
        }
        return Math.max(0,value);
    }
    return String(BigInt(visit(anchor,anchor===1?1:anchor-1,ps.length,true,anchor===1?0:1))*scale - BigInt(cutoff) - (smooth ? 2005000000n : 0n));
}
if (typeof require !== 'undefined' && require.main === module) {
    const [threshold, extra, z, smooth, anchor] = process.argv.slice(2).map(Number);
    console.log(replay(threshold,extra,z,Boolean(smooth),anchor || 1));
}
