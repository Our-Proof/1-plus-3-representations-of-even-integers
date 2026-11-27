// Evaluate second-order Bonferroni on the smallest factor, using exact arrays.
// Input is a sorted array [smallest-factor upper bound, pair count as string].
function adaptiveTriples(input, options) {
    const edges = input.map(([t]) => t);
    const weights = input.map(([,w]) => BigInt(w));
    const primes = [];
    const sieve = new Uint8Array(edges.at(-1) + 1);
    for (let p = 2; p < sieve.length; p++) {
        if (sieve[p]) continue;
        if (p > (options.cutoff||40000)) primes.push(p);
        if (p * p < sieve.length)
            for (let j = p * p; j < sieve.length; j += p) sieve[j] = 1;
    }
    const aux = [];
    for (let q = (options.basePrime||19)+1; q <= options.maxQ; q++) if (!sieve[q]) aux.push(q);
    function histogram(d, minimum) {
        const freq = new Uint32Array(d), profile = new Uint32Array(edges.length);
        let pos = 0, max = 0;
        for (let e = 0; e < edges.length; e++) {
            while (pos < primes.length && primes[pos] <= edges[e]) {
                const n = ++freq[primes[pos++] % d];
                if (n > max) max = n;
            }
            if (minimum) {
                // Called only at individual prime moduli.
                let least = freq[1];
                for (let r = 2; r < d; r++) least = Math.min(least, freq[r]);
                profile[e] = least;
            } else {
                profile[e] = max;
            }
        }
        return profile;
    }
    const whole = histogram(1,false);
    const s = aux.map(q => histogram(q, true));
    const joint = aux.map(() => []);
    for (let i = 0; i < aux.length; i++) {
        for (let j = 0; j < i; j++) {
            joint[i][j] = joint[j][i] = histogram(aux[i] * aux[j],false);
        }
    }
    const result = [];
    for (const F of options.omissions) {
        const active = aux.map((q,i) => i).filter(i => !F.includes(aux[i]));
        let total = 0n;
        for (let e = 0; e < edges.length; e++) {
            // Each choice of a subset gives a legitimate independent lower
            // bound on the union. All selected residue classes may vary with b,c.
            let best = 0;
            const order = active.slice().sort((i,j) => s[j][e]-s[i][e]);
            const chosen = [];
            let gain = 0;
            for (const i of order) {
                let delta = s[i][e];
                for (const j of chosen) delta -= joint[i][j][e];
                if (delta > 0) {
                    chosen.push(i);
                    gain += delta;
                }
            }
            best = Math.max(best, gain);
            total += BigInt(whole[e]-best) * weights[e];
        }
        result.push([F,total.toString()]);
    }
    return result;
}


if(typeof require!=='undefined' && require.main===module){
    const input=JSON.parse(require('node:fs').readFileSync(0,'utf8'));
    const [mode='single',maxQ='89',basePrime='7',cutoff='40000']=process.argv.slice(2);
    const options={maxQ:Number(maxQ),basePrime:Number(basePrime),cutoff:Number(cutoff),omissions:[[]]};
    if(mode==='single'){
        console.log(adaptiveTriples(input,options)[0][1]);
    } else if(mode==='middle'){
        let total=0n;
        for(const [lo,edges] of input)total+=BigInt(adaptiveTriples(edges,{...options,cutoff:lo})[0][1]);
        console.log(String(total));
    } else throw Error('unknown mode');
}
