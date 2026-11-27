function primeSieve(top) {
    const composite=new Uint8Array((top>>>4)+1);
    const marked=p=>composite[p>>>4]&(1<<((p>>>1)&7));
    for (let p=3;p*p<=top;p+=2) {
        if (!marked(p)) for (let n=p*p;n<=top;n+=2*p)
            composite[n>>>4]|=1<<((n>>>1)&7);
    }
    return marked;
}
// Prove uniform small-prime exclusions for actual prime summands in a fixed
// class mod 3^10. No iteration over the target interval occurs.
function checkBank(first=1,stop=59049,z=31,required=22,maxDepth=3,F=59049,base=3,twoSigns=false) {
    const bottom=3000000, top=160000000;
    const primes=[3,5,7,11,13,17,19,23,29,31,37,41,43].filter(p=>p<=z && p!==base);
    if (primes.at(-1)!==z || first<(twoSigns?0:1) || stop>F) throw Error('bad request');
    const marked=primeSieve(top);
    const starts=new Uint32Array(F+1);
    for (let p=bottom+1;p<top;p+=2) if (!marked(p)) ++starts[p%F+1];
    for (let a=1;a<=F;++a) starts[a]+=starts[a-1];
    const bank=new Int32Array(starts[F]), next=starts.slice();
    for (let p=bottom+1;p<top;p+=2) if (!marked(p)) bank[next[p%F]++]=p;
    function pop(x) {
        x=x-((x>>>1)&0x55555555);
        x=(x&0x33333333)+((x>>>2)&0x33333333);
        return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24;
    }
    let nodes=0,smallest=Infinity,least=Infinity,classes=0;
    for (let a=first;a<stop;++a) {
        const keys=twoSigns?[(a+F-1)%F,(a+1)%F].filter(k=>k%base):[a];
        if (!twoSigns && a%base===0) continue;
        const candidates=[];
        for (const key of keys)
            for (let index=starts[key];index<starts[key+1];++index) candidates.push(bank[index]);
        const size=candidates.length, words=Math.ceil(size/32);
        const masks=primes.map(p=>new Uint32Array(p*words)), all=new Uint32Array(words);
        for (let i=0;i<size;++i) {
            const p=candidates[i], word=i>>>5, bit=1<<(i&31);
            all[word]|=bit;
            for (let j=0;j<primes.length;++j) masks[j][(p%primes[j])*words+word]|=bit;
        }
        function prove(live,j) {
            ++nodes;
            let lower=0;
            for (let k=0;k<words;++k) lower+=pop(live[k]);
            for (let h=j;h<primes.length;++h) {
                let worst=0;
                for (let c=1;c<primes[h];++c) {
                    let loss=0;
                    for (let k=0;k<words;++k) loss+=pop(live[k]&masks[h][c*words+k]);
                    worst=Math.max(worst,loss);
                }
                lower-=worst;
            }
            if (lower>=required) {least=Math.min(least,lower);return true;}
            if (j===maxDepth || j===primes.length) return false;
            // The zero target residue excludes no prime from this bank.
            const row=new Uint32Array(words);
            for (let c=1;c<primes[j];++c) {
                for (let k=0;k<words;++k) row[k]=live[k]&~masks[j][c*words+k];
                if (!prove(row,j+1)) return false;
            }
            return true;
        }
        if (!prove(all,0)) return {inconclusive:a,classes,nodes,z,required};
        smallest=Math.min(smallest,size);
        ++classes;
    }
    return {first,stop,bottom,top,F,base,twoSigns,z,required,classes,primeCount:bank.length,
            smallestBank:smallest,nodes,survivors:least};
}
// For powers of two, both signed classes are odd. Record simultaneously
// the exact worst counts after excluding small prime factors of the other addend.
function dyadicBank() {
    const top=160000000, bottom=10000000, marked=primeSieve(top);
    const units=[1,2,4,7,8,11,13,14], unitIndex=new Int8Array(15);
    units.forEach((u,i)=>unitIndex[u]=i);
    const power=22, mask=(1<<power)-1;
    const histogram=new Uint16Array((1<<(power-1))*units.length);
    let total=0;
    for (let p=bottom+1;p<top;p+=2) if (!marked(p)) {
        ++histogram[8*((p&mask)>>>1)+unitIndex[p%15]];
        ++total;
    }
    const rows=[];
    for (let i=power;i>=17;--i) {
        const size=1<<i, classes=size/2;
        const worst=[Infinity,Infinity,Infinity];
        for (let k=0;k<size;k+=2) {
            const x=8*(((k-1)&(size-1))>>>1),y=8*((k+1)>>>1);
            const totals=[0,0,0], fives=[0,0,0,0,0], both=new Int16Array(15);
            let sum=0;
            for (let j=0;j<8;++j) {
                const n=histogram[x+j]+histogram[y+j], u=units[j];
                sum+=n;totals[u%3]+=n;fives[u%5]+=n;both[u]+=n;
            }
            worst[0]=Math.min(worst[0],sum);
            worst[1]=Math.min(worst[1],sum-Math.max(totals[1],totals[2]));
            for (const a of units)
                worst[2]=Math.min(worst[2],sum-totals[a%3]-fives[a%5]+both[a]);
        }
        rows.push({i,classes,worst});
        for (let j=0;j<classes*4;++j) histogram[j]+=histogram[classes*4+j];
    }
    return {bottom,top,total,rows};
}
if (typeof module!=='undefined' && typeof require!=='undefined' && require.main===module) {
    const args=process.argv.slice(2);
    console.log(JSON.stringify(args[0]==='dyadic'?dyadicBank():checkBank(...args.map(Number))));
}
