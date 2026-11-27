// A unit counts 256 possible witnesses. All node totals and products are exact integers.
function auditBaseline(extra) {
    const UNIT=256n, MASS=95650000000000000n, END=4010000000000000000n;
    const unitMass=Number(MASS/UNIT);
    const ceilUnits=n=>Number((n+UNIT-1n)/UNIT);
    const scaledEnd=ceilUnits(END);
    const cut=40000;
    const composite=new Uint8Array(cut+1);
    let pList=[];
    for(let p=2;p<=cut;p++) if(!composite[p]) {
        for(let a=p*p;a<=cut;a+=p) composite[a]=1;
        if(p>23 && p!==extra) pList.push(p);
    }
    let nextPow=Array.from({length:56},(_,i)=>2**i);
    const error=nextPow.map((_,i)=>ceilUnits(4010000000n+336840000n*BigInt(i)));
    function kOf(n) {
        let k=Math.floor(Math.log2(n));
        while(nextPow[k]<n) k++;
        while(k && nextPow[k-1]>=n) k--;
        return k;
    }
    function bound(d,ph,ix,side) {
        let k=kOf(d);
        // +/-2 covers floating division and the true rounded main numerator.
        // For B/d and BT d>=29 and phi>=28 wherever side=upper.
        let val= side ? Math.floor(unitMass/ph)-error[k]-2 :
            Math.min(Math.ceil(unitMass/ph)+error[k]+2,Math.ceil(scaledEnd/d)+2);
        if(!side && 420>7*k) val=Math.min(val,Math.ceil((scaledEnd/ph)*(20/(420-7*k)))+2);
        for(let j=0;j<ix;j++) {
            if(side && val<=0) return 0;
            const q=pList[j], newPh=ph*(q-1);
            if(!side && unitMass/newPh<error[0]-4) break;
            const newD=d*q;
            if(!Number.isSafeInteger(newPh) || !Number.isSafeInteger(newD)) throw Error('unsafe');
            if(!side && unitMass/newPh<error[kOf(newD)]-4) break;
            val-=bound(newD,newPh,j,!side);
        }
        return Math.max(0,val);
    }
    return String(UNIT*BigInt(bound(1,1,pList.length,true))-BigInt(cut));
}
if (typeof require!=='undefined' && require.main===module) {
    for (const q of [0,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89]) {
        console.log(q,auditBaseline(q));
    }
}
