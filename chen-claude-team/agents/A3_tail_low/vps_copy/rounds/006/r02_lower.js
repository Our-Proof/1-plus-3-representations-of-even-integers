// Return a conservative full-interval Buchstab certificate in 2^14-witness units.
// Rows contain exact upper bounds on 1000 log p and 1000 (p-2)log p/(p-1).
function fullLower(rows, skipped, anchor, z) {
    const S=16384n, J=95650000000000000n, B=4010000000000000000n;
    const ceilUnits=n=>Number((n+S-1n)/S);
    const jl=Number(J/S),ju=ceilUnits(J),bt=ceilUnits(2n*B);
    const span=42835; // floor(1000 log B) is independently checked by the caller.
    const data=rows.filter(([p])=>p<=z && p!==anchor && !skipped.includes(p));
    const base=anchor===3?rows.find(([p])=>p===3):[1,0,0];
    function eps(b) {return Math.ceil((3875000000+463000*b)/Number(S))+1;}
    function raw(f,b,lower) {
        return lower?Math.floor(jl/f)-eps(b)-1:Math.ceil(ju/f)+eps(b)+1;
    }
    function rec(f,l,b,end,lower) {
        let v=raw(f,b,lower);
        if(!lower && span>l) {
            const denom=f*(span-l)/1000;
            if(denom>=1) v=Math.min(v,Math.ceil(bt/denom)+2);
        }
        for(let i=0;i<end;i++) {
            if(lower && v<=0) return 0;
            const [p,pi,bi]=data[i], nf=f*(p-1), nb=b+bi;
            if(!Number.isSafeInteger(nf)) throw Error('unsafe totient');
            if(!lower && raw(nf,nb,true)<=0) break;
            v-=rec(nf,l+pi,nb,i,!lower);
        }
        return Math.max(0,v);
    }
    const f0=anchor===3?2:1;
    return String(BigInt(rec(f0,base[1],base[2],data.length,true))*S-BigInt(z));
}

if (typeof require !== 'undefined' && require.main === module) {
    const rows=JSON.parse(require('fs').readFileSync(0,'utf8'));
    const small=[3,5,7,11,13];
    if (process.argv[2]==='extra') {
        const skipped=[5,7,11,13,17,19,23,29,31];
        for (const q of [37,41,43,47,53,59,61,67,71,73,79,83])
            console.log(q,fullLower(rows,skipped.concat(q),3,30000));
    } else {
        for(let k=0;k<32;k++) {
            const skipped=small.filter((q,i)=>k&(1<<i));
            const D=skipped.reduce((a,b)=>a*b,1);
            const val=BigInt(fullLower(rows,skipped,skipped.includes(3)?1:3,30000));
            console.log(D,String(val>0n?val:0n));
        }
    }
}
