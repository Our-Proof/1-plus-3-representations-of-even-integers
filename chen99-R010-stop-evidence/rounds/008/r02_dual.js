// Independent two-residue audit. Inclusion-exclusion within every auxiliary row
// uses its total, both marginal forbidden-class counts, and their intersection.
function dualAudit(input) {
    const z=40000, edges=input.map(v=>v[0]), weights=input.map(v=>BigInt(v[1]));
    const primes=[], aux=[], composite=new Uint8Array(edges.at(-1)+1);
    for(let p=2;p<composite.length;p++) if(!composite[p]) {
        for(let j=p*p;j<composite.length;j+=p) composite[j]=1;
        if(p>=19&&p<=89) aux.push(p);
        if(p>z) primes.push(p);
    }
    const re7=primes.map(p=>p%7-1), re17=primes.map(p=>p%17-1);
    function profile(d,low) {
        const pop=new Uint32Array(d), first=new Uint32Array(6*d);
        const second=new Uint32Array(16*d), both=new Uint32Array(96*d);
        const rowMin=new Uint32Array(d), hist=new Int32Array(primes.length+1);
        hist[0]=d-1;  // d prime for a lower bound. Only the d-1 unit rows occur.
        let pos=0, least=0, highest=0;
        const answer=new Uint32Array(edges.length);
        for(let j=0;j<edges.length;j++) {
            while(pos<primes.length && primes[pos]<=edges[j]) {
                const u=primes[pos]%d, s=re7[pos], t=re17[pos]; pos++;
                const n=++pop[u], a=6*u, b=16*u, c=96*u;
                first[a+s]++; second[b+t]++; both[c+16*s+t]++;
                if(!low && n<=highest) continue;
                let best=low?n:0;
                for(let r=0;r<6;r++) {
                    const free=n-first[a+r];
                    if(!low && free<=Math.max(best,highest)) continue;
                    for(let k=0;k<16;k++) {
                        const value=free-second[b+k]+both[c+16*r+k];
                        best=low?Math.min(best,value):Math.max(best,value);
                    }
                }
                if(low) {
                    if(best!==rowMin[u]) {hist[rowMin[u]]--; hist[best]++; rowMin[u]=best;}
                    while(!hist[least]) least++;
                } else highest=Math.max(highest,best);
            }
            answer[j]=low?least:highest;
        }
        return answer;
    }
    const base=profile(1,false), singles=aux.map(q=>profile(q,true));
    const pairs=aux.map(()=>Array(aux.length));
    for(let i=0;i<aux.length;i++) for(let j=0;j<i;j++) {
        pairs[i][j]=pairs[j][i]=profile(aux[i]*aux[j],false);
    }
    const groups=edges.map(x=>Math.floor((x-z)/50000));
    const length=groups.at(-1)+1, unit=1000000n;
    function regroup(values,down) {
        const sums=Array(length).fill(0n);
        for(let i=0;i<edges.length;i++) sums[groups[i]]+=weights[i]*BigInt(values[i]);
        return sums.map(v=>Number(down?v/unit:(v+unit-1n)/unit));
    }
    const S=singles.map(row=>regroup(row,true));
    const P=pairs.map((row,i)=>row.map((v,j)=>i===j?undefined:regroup(v,false)));
    const keys=aux.map((_,i)=>i);
    function order(s,i) {return [...keys].sort((a,b)=>s[b][i]-s[a][i]||a-b);}
    function saved(s,p,idx,blocked,ranking) {
        let gain=0;
        const chosen=[];
        for(const j of ranking) {
            if(blocked&(1<<j)) continue;
            let delta=s[j][idx];
            for(const k of chosen) delta-=p[j][k][idx];
            if(delta>0){gain+=delta;chosen.push(j);}
        }
        if(!Number.isSafeInteger(gain))throw Error('unsafe gain');
        return gain;
    }
    const baseMass=base.reduce((h,v,i)=>h+BigInt(v)*weights[i],0n);
    let empty=baseMass;
    for(let i=0;i<edges.length;i++) empty-=weights[i]*BigInt(saved(singles,pairs,i,0,order(singles,i)));
    const ranks=Array.from({length},(_,i)=>order(S,i));
    const n=1<<aux.length, factors=Array(n), max={}, arg={}, totals={};
    const A=4000000000000000000n,B=4010000000000000000n;
    for(let mask=0;mask<n;mask++) {
        const lowest=mask & -mask, index=31-Math.clz32(lowest);
        const d=mask?factors[mask^lowest]*BigInt(aux[index]):4290n;
        factors[mask]=d;
        if(B/d===(A-1n)/d)continue;
        let upper=empty;
        if(mask){
            let sum=0;
            for(let g=0;g<length;g++) sum+=saved(S,P,g,mask,ranks[g]);
            if(!Number.isSafeInteger(sum))throw Error('unsafe total');
            upper=baseMass-BigInt(sum)*unit;
        }
        const q=mask?aux[index]:0;
        const cls=q===0?'empty':q===19?(mask&2?'19+23':'19-only'):q===23?'23':q<=31?'29..31':q<=47?'37..47':'53+';
        totals[cls]=(totals[cls]||0)+1;
        if(max[cls]===undefined || max[cls]<upper) {
            max[cls]=upper;arg[cls]=keys.filter(i=>mask&(1<<i)).map(i=>aux[i]);
        }
    }
    return {edgeCount:edges.length,baseMass:String(baseMass),max:Object.fromEntries(Object.entries(max).map(([k,v])=>[k,String(v)])),arg,totals};
}
if(typeof require!=='undefined' && require.main===module) {
    const data=JSON.parse(require('fs').readFileSync(0,'utf8'));
    console.log(JSON.stringify(dualAudit(data)));
}
