// Independently add to every allowed (mod 11, mod 13) pair, then take extrema.
// Input is the array of [smallest-factor bound, factor-pair weight].
function audit3570(input, all=false, taper=false, third=false) {
    const z=40000, cap=input.at(-1)[0], flags=new Uint8Array(cap+1);
    const primes=[], aux=[];
    for (let p=2; p<=cap; ++p) if (!flags[p]) {
        if (p>z) primes.push(p);
        if ((all&&!third?17:19)<=p && p<=89) aux.push(p);
        for (let m=p*p; m<=cap; m+=p) flags[m]=1;
    }
    const allowed=Array.from({length:143},(_,a)=>{
        const out=[];
        for(let s=1;s<11;s++) for(let t=1;t<13;t++)
            if(s!==a%11 && t!==a%13) out.push((s-1)*12+t-1);
        return new Uint8Array(out);
    });
    const groups=input.map(([x])=>Math.floor((x-z)/25000));
    const weights=input.map(([,n])=>BigInt(n)), G=1+groups.at(-1);
    const scale=taper?1000000n:1n, unit=1000000n*scale;
    function profile(d,minimal,full=false) {
        const cells=new Uint32Array(120*d);
        const bucket=minimal?new Uint32Array(primes.length+1):null;
        if (minimal) bucket[0]=120*(d-1);
        const sums=Array(G).fill(0n);
        let j=0, val=0;
        for(let i=0;i<input.length;i++) {
            while(j<primes.length && primes[j]<=input[i][0]) {
                const a=primes[j++], off=(a%d)*120;
                const list=allowed[a%143];
                if (minimal) {
                    for(let k=0;k<list.length;k++) {
                        const index=off+list[k], old=cells[index]++;
                        --bucket[old]; ++bucket[old+1];
                    }
                    while(!bucket[val]) ++val;
                } else {
                    for(let k=0;k<list.length;k++) {
                        const value=++cells[off+list[k]];
                        if(value>val) val=value;
                    }
                }
            }
            sums[groups[i]]+=weights[i]*BigInt(val);
        }
        return full?sums.reduce((a,b)=>a+b):sums.map(n=>Number(minimal?n/unit:(n+unit-1n)/unit));
    }
    // With 17 as a third forbidden unit, retain totals for permitted
    // (11,13) pairs and each actually occupied residue of 17.
    function profileThree(d, minimal) {
        const count=120*d, totals=new Uint32Array(count);
        const by17=new Uint32Array(16*count);
        const extreme=new Uint32Array(count), leastCount=new Uint8Array(count).fill(16);
        const hist=new Uint32Array(primes.length+1);
        hist[0]=120*(d===1?1:d-1);
        let j=0, val=0;
        const sums=Array(G).fill(0n);
        for(let i=0;i<input.length;++i) {
            while(j<primes.length && primes[j]<=input[i][0]) {
                const a=primes[j++], off=(a%d)*120, c=a%17-1;
                for(const ab of allowed[a%143]) {
                    const row=off+ab, k=16*row+c, prev=totals[row]-extreme[row];
                    ++totals[row];
                    const v=++by17[k];
                    if(minimal) {
                        if(v>extreme[row]) extreme[row]=v;
                        --hist[prev]; ++hist[totals[row]-extreme[row]];
                    } else {
                        if(v===extreme[row]+1 && --leastCount[row]===0) {
                            ++extreme[row];
                            for(let h=16*row;h<16*row+16;++h)
                                if(by17[h]===extreme[row]) ++leastCount[row];
                        }
                        val=Math.max(val,totals[row]-extreme[row]);
                    }
                }
                if(minimal) while(!hist[val]) ++val;
            }
            sums[groups[i]]+=weights[i]*BigInt(val);
        }
        return minimal?sums.map(n=>Number(n/unit)):sums.reduce((a,b)=>a+b);
    }
    const base=third?profileThree(1,false):profile(1,false,true);
    const singles=aux.map(p=>third?profileThree(p,true):profile(p,true));
    const pairs=Array.from(aux,()=>[]);
    for(let j=0;j<aux.length;j++) for(let i=0;i<j;i++)
        pairs[j][i]=pairs[i][j]=profile(aux[i]*aux[j],false);
    const ord=Array.from({length:G},(_,g)=>aux.map((_,i)=>i).sort((i,j)=>singles[j][g]-singles[i][g]));
    const n=1<<aux.length, products=new Array(n);
    products[0]=all?210n:3570n;
    const A=4000000000000000000n, B=4010000000000000000n;
    const max={};
    let masks=0;
    for(let mask=0;mask<n;mask++) {
        const low=mask&-mask, least=low?31-Math.clz32(low):-1;
        if (mask) products[mask]=products[mask-low]*BigInt(aux[least]);
        const d=products[mask];
        if(B/d===(A-1n)/d) continue;
        ++masks;
        let saving=0;
        for(let g=0;g<G;g++) {
            const selected=[];
            for(const i of ord[g]) {
                if(mask&(1<<i)) continue;
                let gain=singles[i][g];
                for(const j of selected) gain-=pairs[i][j][g];
                if(gain>0) { saving+=gain; selected.push(i); }
            }
        }
        const u=(base-unit*BigInt(saving)+scale-1n)/scale;
        let key=least<0?0:aux[least];
        if (all) {
            const next=mask-low;
            const second=next?aux[31-Math.clz32(next & -next)]:0;
            key=key+","+second;
        }
        if(max[key]===undefined || u>BigInt(max[key])) max[key]=String(u);
    }
    return {base:String(base),masks,max};
}
if(typeof require!=='undefined' && require.main===module) {
    const fs=require('node:fs');
    console.log(JSON.stringify(audit3570(JSON.parse(fs.readFileSync(0,'utf8')),process.argv.includes('--all'),process.argv.includes('--taper'),process.argv.includes('--third'))));
}
