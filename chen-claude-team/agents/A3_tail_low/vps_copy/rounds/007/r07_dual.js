// Adapt the verified two-modulus residue histograms of rounds/006/r08_joint.js.
// Here 7 and 17 are both known not to divide N, and 13#/7 divides N.
function dualMasks(input, z=40000, maxQ=89) {
    const edges=input.map(e=>e[0]), weights=input.map(e=>BigInt(e[1]));
    const composite=new Uint8Array(edges.at(-1)+1), primes=[],aux=[];
    for(let p=2;p<composite.length;p++)if(!composite[p]) {
        for(let k=p*p;k<composite.length;k+=p)composite[k]=1;
        if(p>17&&p<=maxQ)aux.push(p);
        if(p>z)primes.push(p);
    }
    const changed=Array.from({length:119},(_,r)=>{
        const list=[];
        for(let a=1;a<7;a++)for(let b=1;b<17;b++)if(r%7===a||r%17===b)
            list.push((a-1)*16+b-1);
        return list;
    });
    function profile(d,lower) {
        const blocked=new Uint32Array(96*d),total=new Uint32Array(d);
        const atmin=new Uint8Array(d).fill(96),mi=new Uint32Array(d),ma=new Uint32Array(d);
        const freq=new Int32Array(primes.length+1);
        freq[0]=d-1; // the lower direction is used at single prime d only
        let least=0,highest=0,pos=0;
        const out=new Uint32Array(edges.length);
        for(let j=0;j<edges.length;j++){
            while(pos<primes.length && primes[pos]<=edges[j]){
                const a=primes[pos++],b=a%d,old=total[b]-ma[b],offset=96*b;
                ++total[b];
                for(const mask of changed[a%119]){
                    const cell=offset+mask;
                    if(blocked[cell]===mi[b])--atmin[b];
                    if(++blocked[cell]>ma[b])ma[b]=blocked[cell];
                }
                if(atmin[b]===0){
                    ++mi[b];
                    let count=0;
                    for(let k=offset;k<offset+96;k++)if(blocked[k]===mi[b])++count;
                    atmin[b]=count;
                }
                if(lower){
                    --freq[old];
                    ++freq[total[b]-ma[b]];
                    while(freq[least]===0)++least;
                }else highest=Math.max(highest,total[b]-mi[b]);
            }
            out[j]=lower?least:highest;
        }
        return out;
    }
    const base=profile(1,false);
    const single=aux.map(q=>profile(q,true)),pairs=aux.map(()=>[]);
    for(let i=0;i<aux.length;i++)for(let j=0;j<i;j++)pairs[i][j]=pairs[j][i]=profile(aux[i]*aux[j],false);
    const group = edges.map(t=>Math.floor((t-z)/50000));
    const count = 1+group.at(-1), unit=1000000n;
    const mass = base.reduce((v,a,i)=>v+BigInt(a)*weights[i],0n);
    function condense(row, lower) {
        const sums=Array(count).fill(0n);
        for(let i=0;i<edges.length;i++) sums[group[i]]+=BigInt(row[i])*weights[i];
        return sums.map(v=>Number(lower ? v/unit : (v+unit-1n)/unit));
    }
    const sig=single.map(row=>condense(row,true));
    const pig=pairs.map((row,i)=>row.map((u,j)=>i===j?undefined:condense(u,false)));
    function precision(data, order, index, fixed, collision) {
        const chosen=[];
        let sum=0;
        for(const a of order) {
            if(fixed & (1<<a)) continue;
            let gain=data[a][index];
            for(const b of chosen) gain-=collision[a][b][index];
            if(gain>0) { chosen.push(a); sum+=gain; }
        }
        return sum;
    }
    const indices=aux.map((_,i)=>i);
    const orders=Array.from({length:count},(_,g)=>indices.slice().sort((a,b)=>sig[b][g]-sig[a][g]));
    let empty=mass;
    for(let i=0;i<edges.length;i++) {
        const order=indices.slice().sort((a,b)=>single[b][i]-single[a][i]);
        empty-=weights[i]*BigInt(precision(single,order,i,0,pairs));
    }
    const A=4000000000000000000n,B=4010000000000000000n;
    const peak = {}, second = {};
    let masks=0;
    function visit(i, mod, fixed, least) {
        if(B/mod===(A-1n)/mod) return;
        if(i===aux.length) {
            masks++;
            let saving=0;
            for(let g=0;g<count;g++) saving+=precision(sig,orders[g],g,fixed,pig);
            const upper=fixed===0?empty:mass-unit*BigInt(saving);
            if(peak[least]===undefined || BigInt(peak[least])<upper) peak[least]=String(upper);
            if(least===19) {
                const key=aux.slice(1).find((q,j)=>fixed & (1<<(j+1)))||0;
                if(second[key]===undefined || BigInt(second[key])<upper) second[key]=String(upper);
            }
            return;
        }
        visit(i+1,mod,fixed,least);
        visit(i+1,mod*BigInt(aux[i]),fixed|(1<<i),least||aux[i]);
    }
    visit(0,4290n,0,0);
    return {masks,peak,second};
}
if(typeof require!=='undefined' && require.main===module) {
    const fs=require('node:fs');
    console.log(JSON.stringify(dualMasks(JSON.parse(fs.readFileSync(0,'utf8')))));
}
