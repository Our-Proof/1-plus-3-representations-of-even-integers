// Directed integer intervals in units of 16384. Inputs come from r05_refine.py.
function refine(profile, skip, cutoffs, anchor=1) {
    const S=16384n, top=BigInt(profile.end), J=0n;
    const positiveCeil=n=>Number((n+S-1n)/S);
    const jlo=Number((J-0n)/S);
    const jhi=positiveCeil(J+0n);
    const up=positiveCeil(top), bt=positiveCeil(2000n*top/1000n);
    // In the BT quotient, multiply denominator by 1/1000 to avoid overflow.
    const rows=profile.primes.filter(r=>!skip.includes(r[0]) && r[0]!==anchor);
    const sval=Number(S);
    function coefficients(values, lower) {
        return values.map(([n,c,s])=>[lower?Number(BigInt(n)/S):positiveCeil(BigInt(n)),c,s]);
    }
    const lowProfiles=profile.low?coefficients(profile.low,true):null;
    const highProfiles=profile.high?coefficients(profile.high,false):null;
    const envelopeCache=new Map();
    function shortlist(all,f,disc,lower){
        const k=Math.floor(Math.log2(f)), b=Math.floor(disc/1000);
        const key=10000*k+2*b+Number(lower);
        let list=envelopeCache.get(key);
        if(list) return list;
        const lo=2**(k-0.001), hi=2**(k+1.001);
        const direction=lower?1:-1;
        list=all.filter(i=>!all.some(j=>{
            const n=direction*(j[0]-i[0]), c=j[1]-i[1], s=j[2]-i[2];
            const floorGain=n/(n>0?hi:lo)-(c+s*1000*(s>0?b+1:b))/sval;
            return floorGain>20;
        }));
        envelopeCache.set(key,list);
        return list;
    }
    function raw(f,disc,lower) {
        if(lowProfiles) {
            let best=lower?-Infinity:Infinity;
            for(const [num,c,s] of shortlist(lower?lowProfiles:highProfiles,f,disc,lower)){
                const e=Math.ceil((c+s*disc)/sval)+1;
                best=lower?Math.max(best,Math.floor(num/f)-e-1):Math.min(best,Math.ceil(num/f)+e+1);
            }
            return best;
        }
        const e=Math.ceil((profile.plain+profile.slope*disc)/sval)+1;
        return lower ? Math.floor(jlo/f)-e-1 : Math.ceil(jhi/f)+e+1;
    }
    function visit(d,f,logs,disc,omega,end,lower) {
        let v=raw(f,disc,lower);
        if (!lower) {
            v=Math.min(v,Math.ceil(up/d)+1);
            if(logs<profile.span) {
                const add=Math.ceil((profile.cubes+(Math.ceil(profile.squares/d)+1)*2**omega)/sval)+1;
                const btCap=Math.ceil(bt/(f*(profile.span-logs)/1000))+2;
                v=Math.min(v,btCap+add);
            }
        }
        for(let i=0;i<end;i++) {
            if(lower && v<=0) return 0;
            const [p,l,c]=rows[i],nf=f*(p-1),nb=disc+c;
            if(!lower && raw(nf,nb,true)<=0) break;
            const nd=d*p;
            if(!Number.isSafeInteger(nd)||!Number.isSafeInteger(nf)) throw Error('unsafe modulus');
            v-=visit(nd,nf,logs+l,nb,omega+1,i,!lower);
        }
        return Math.max(0,v);
    }
    const base=anchor===1?[1,0,0]:profile.primes.find(r=>r[0]===anchor);
    const f0=anchor===1?1:anchor-1, w0=anchor===1?0:1;
    let i=0,v=raw(f0,base[2],true);
    return cutoffs.map(z=>{
        for(;i<rows.length && rows[i][0]<=z;i++){
            const [p,l,c]=rows[i];
            v-=visit(anchor*p,f0*(p-1),l+base[1],c+base[2],w0+1,i,false);
        }
        return [z,String(BigInt(Math.max(0,v))*S-BigInt(z)-BigInt(profile.powers))];
    });
}

if(typeof require!=='undefined'&&require.main===module){
    const fs=require('node:fs');
    const model=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
    model.primes=JSON.parse(fs.readFileSync(process.argv[3],'utf8'));
    console.log(refine(model,process.argv.slice(4).map(Number),[model.z]));
}
if(typeof module!=='undefined')module.exports=refine;
