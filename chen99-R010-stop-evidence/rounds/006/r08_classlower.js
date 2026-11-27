// Scale all masses by 1e6 and round the leaves outwards, for faster small integers.
function classLower(omitted, smooth=false, base=19) {
    const cut=40000, flags=new Uint8Array(cut+1), sieve=[];
    for(let p=2;p<=cut;p++)if(!flags[p]){
        if(p>base&&!omitted.includes(p))sieve.push(p);
        for(let j=p*p;j<=cut;j+=p)flags[j]=1;
    }
    const J=smooth?92111263109:95650000000, B=4010000000000;
    const Jupper=J+(smooth?1:0);
    function leafData(d) {
        const m=d-1;
        return m<4294967296?32-Math.clz32(m):64-Math.clz32(Math.floor(m/4294967296));
    }
    function err(k){return smooth?550+90*k:4010+Math.ceil(33684*k/100);}
    function branch(d,phi,end,lower,omega){
        if(!Number.isSafeInteger(d)||!Number.isSafeInteger(phi))throw Error("unsafe modulus");
        const k=leafData(d);
        let worth=lower?Math.floor(J/phi)-err(k):Math.ceil(Jupper/phi)+err(k);
        if(!lower){
            worth=Math.min(worth,Math.ceil(B/d)+1);
            const line=420-7*k;
            if(line>0){
                if(!Number.isSafeInteger(phi*line))throw Error("unsafe denominator");
                const powers=smooth?2+Math.ceil((Math.ceil(2003000000/d)+1)*2**omega/1000000):0;
                worth=Math.min(worth,Math.ceil(20*B/(phi*line))+1+powers);
            }
        }
        for(let i=0;i<end;i++){
            if(lower&&worth<=0)break;
            const p=sieve[i], nd=d*p,nf=phi*(p-1);
            if(!lower && Math.floor(J/nf)<=err(leafData(nd)))break;
            worth-=branch(nd,nf,i,!lower,omega+1);
        }
        return Math.max(0,worth);
    }
    return (BigInt(branch(1,1,sieve.length,true,0))*1000000n-BigInt(cut)-(smooth?2005000000n:0n)).toString();
}

if(typeof require!=='undefined' && require.main===module){
    const [base=19,smooth=1,...extra]=process.argv.slice(2).map(Number);
    console.log(classLower(extra,Boolean(smooth),base));
}
