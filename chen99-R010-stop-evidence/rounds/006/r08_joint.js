// Condition both the single- and double-modulus profiles on avoiding the
// two base residues of 11 and 13. input rows are [endpoint, pair mass].
function jointTriples(input, z=40000, maxQ=89, returnProfile=0,wa=11,wb=13) {
    const custom=wa!==11||wb!==13;
    if(custom&&returnProfile!==5)throw Error('custom base only in short profiles');
    const units=(wa-1)*(wb-1),modW=wa*wb;
    const edges=input.map(e=>e[0]), weights=input.map(e=>BigInt(e[1]));
    const composite=new Uint8Array(edges.at(-1)+1), primes=[],aux=[];
    for(let p=2;p<composite.length;p++)if(!composite[p]) {
        for(let k=p*p;k<composite.length;k+=p)composite[k]=1;
        if(p>(custom?5:13)&&p!==wa&&p!==wb&&p<=maxQ&&(returnProfile<6||p!==17))aux.push(p);
        if(p>z)primes.push(p);
    }
    const changed=Array.from({length:modW},(_,r)=>{
        const list=[];
        for(let a=1;a<wa;a++)for(let b=1;b<wb;b++)if(r%wa===a||r%wb===b)
            list.push((a-1)*(wb-1)+b-1);
        return list;
    });
    function profile(d,lower) {
        const blocked=new Uint32Array(units*d),total=new Uint32Array(d);
        const atmin=new Uint16Array(d).fill(units),mi=new Uint32Array(d),ma=new Uint32Array(d);
        const freq=new Int32Array(primes.length+1);
        freq[0]=d===1?1:d-1; // the lower direction is used at single prime d only
        let least=0,highest=0,pos=0;
        const out=new Uint32Array(edges.length);
        for(let j=0;j<edges.length;j++){
            while(pos<primes.length && primes[pos]<=edges[j]){
                const a=primes[pos++],b=a%d,old=total[b]-ma[b],offset=units*b;
                ++total[b];
                for(const mask of changed[a%modW]){
                    const cell=offset+mask;
                    if(blocked[cell]===mi[b])--atmin[b];
                    if(++blocked[cell]>ma[b])ma[b]=blocked[cell];
                }
                if(atmin[b]===0){
                    ++mi[b];
                    let count=0;
                    for(let k=offset;k<offset+units;k++)if(blocked[k]===mi[b])++count;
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
    if(returnProfile===5){
        const counts=Object.fromEntries(aux.map(q=>[q,Array.from(profile(q,false))]));
        return JSON.stringify({edges,base:Array.from(profile(1,true)),counts});
    }
    function profile3(d,lower,changes){
        const cells=1920,row=new Uint32Array(d),block=new Uint32Array(cells*d),max=new Uint32Array(d);
        const hist=new Int32Array(primes.length+1);hist[0]=d===1?1:d-1;
        const minrow=new Uint32Array(d),atmin=new Uint16Array(d).fill(cells);
        let highest=0;
        let least=0,pos=0;
        const out=new Uint32Array(edges.length);
        for(let j=0;j<edges.length;j++){
            while(pos<primes.length&&primes[pos]<=edges[j]&&(returnProfile!==7||primes[pos]<1600000)){
                const a=primes[pos++],b=a%d,old=row[b]-max[b],offset=cells*b;
                ++row[b];
                for(const i of changes[a%2431]){
                    if(!lower&&block[offset+i]===minrow[b])--atmin[b];
                    const value=++block[offset+i];
                    if(value>max[b])max[b]=value;
                }
                if(lower){hist[old]--;hist[row[b]-max[b]]++;while(!hist[least])least++;}
                else{
                    if(!atmin[b]){
                        ++minrow[b];let n=0;
                        for(let k=offset;k<offset+cells;k++)if(block[k]===minrow[b])n++;
                        atmin[b]=n;
                    }
                    highest=Math.max(highest,row[b]-minrow[b]);
                }
            }
            out[j]=lower?least:highest;
        }
        return out;
    }
    let change3=null;
    if(returnProfile>=6){
        change3=Array.from({length:2431},(_,r)=>{
            if(r%11===0||r%13===0||r%17===0)return null;
            const ids=[];
            for(let a=1;a<11;a++)for(let b=1;b<13;b++)for(let c=1;c<17;c++)
                if(r%11===a||r%13===b||r%17===c)ids.push(((a-1)*12+b-1)*16+c-1);
            return Uint16Array.from(ids);
        });
    }
    if(returnProfile===7){
        const counts=Object.fromEntries(aux.map(q=>[q,Array.from(profile3(q,false,change3))]));
        return JSON.stringify({edges,base:Array.from(profile3(1,true,change3)),counts});
    }
    const base=change3?profile3(1,false,change3):profile(1,false);
    const single=aux.map(q=>change3?profile3(q,true,change3):profile(q,true));
    const pairs=aux.map(()=>[]);
    for(let i=0;i<aux.length;i++)for(let j=0;j<i;j++)pairs[i][j]=pairs[j][i]=profile(aux[i]*aux[j],false);

    if(returnProfile>=2&&returnProfile!==8) {
        const unit=(returnProfile===4||returnProfile===6)?1000000000000n:1000000n;
        const group=edges.map(t=>Math.floor((t-z)/25000)), G=group.at(-1)+1;
        function integrate(profile,lo){
            const exact=Array(G).fill(0n);
            for(let e=0;e<edges.length;e++)exact[group[e]]+=BigInt(profile[e])*weights[e];
            return exact.map(n=>Number(lo?n/unit:(n+unit-1n)/unit));
        }
        const whole=base.reduce((n,h,e)=>n+BigInt(h)*weights[e],0n);
        const si=single.map(h=>integrate(h,true));
        const ov=aux.map(()=>[]);
        for(let i=0;i<aux.length;i++)for(let j=0;j<i;j++)ov[i][j]=ov[j][i]=integrate(pairs[i][j],false);
        const orders=Array.from({length:G},(_,g)=>aux.map((_,i)=>i).sort((a,b)=>si[b][g]-si[a][g]));
        const bins={};
        let masks=0;
        function walk(i,prod,F){
            if(4010000000000000000n/prod===3999999999999999999n/prod)return;
            if(i<aux.length){
                if(returnProfile>=3||aux[i]!==17)walk(i+1,prod,F);
                F.push(i);walk(i+1,prod*BigInt(aux[i]),F);F.pop();
                return;
            }
            masks++;
            const set=new Set(F);let saving=0;
            for(let g=0;g<G;g++){
                const chosen=[];
                for(const a of orders[g])if(!set.has(a)){
                    let delta=si[a][g];
                    for(const b of chosen)delta-=ov[a][b][g];
                    if(delta>0){saving+=delta;chosen.push(a);}
                }
            }
            const mass=whole-unit*BigInt(saving);
            const U=(returnProfile===4||returnProfile===6)?(mass+999999n)/1000000n:mass;
            const q=F.length>1?aux[F[1]]:0;
            const key=returnProfile>=3?((F.length?aux[F[0]]:0)+","+q):q;
            if(!bins[key]||U>BigInt(bins[key][0]))bins[key]=[String(U),F.map(a=>aux[a])];
        }
        walk(0,210n,[]);
        return JSON.stringify({masks,whole:String(whole),bins});
    }

    let upper=0n;
    const profileRows=[];
    for(let e=0;e<edges.length;e++){
        const order=aux.map((_,i)=>i).sort((a,b)=>single[b][e]-single[a][e]), chosen=[];
        let savings=0;
        for(const i of order){
            let delta=single[i][e];
            for(const j of chosen)delta-=pairs[i][j][e];
            if(delta>0){chosen.push(i);savings+=delta;}
        }
        upper+=weights[e]*BigInt(base[e]-savings);
        if(returnProfile===1)profileRows.push([edges[e],base[e]-savings]);
    }
    return returnProfile===8?String((upper+999999n)/1000000n):returnProfile?JSON.stringify(profileRows):upper.toString();
}
if(typeof require!=='undefined' && require.main===module){
    const edges=JSON.parse(require('node:fs').readFileSync(0,'utf8'));
    console.log(jointTriples(edges,...process.argv.slice(2).map(Number)));
}
