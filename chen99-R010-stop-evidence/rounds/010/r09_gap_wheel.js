// Lower bound the number of wheel-compatible offsets in every short block.
function audit(n,top){
    const small=[5,7,11,13], extra=17;
    const ps=[19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97].filter(p=>p<=top);
    const W=small.reduce((a,b)=>a*b,1);
    const pop=x=>{
        x=x-((x>>>1)&0x55555555);
        x=(x&0x33333333)+((x>>>2)&0x33333333);
        return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24;
    };
    function classes(q){
        const m=Array.from({length:q},()=>[0,0,0]);
        for(let i=0;i<n;i++)m[i%q][i>>>5]|=1<<(i&31);
        return m;
    }
    const base=small.map(classes),middle=classes(extra);
    const debts=ps.map(q=>[q,classes(q)]);
    const init=[0,0,0];
    for(let i=0;i<n;i++)init[i>>>5]|=1<<(i&31);
    const coarse=ps.reduce((a,p)=>a+Math.ceil(n/p),0);
    let worst=1000,unproved=0;
    for(let phase=0; phase<W;phase++){
        let [a,b,c]=init;
        small.forEach((q,i)=>{
            const f=base[i][phase%q];
            a&=~f[0];b&=~f[1];c&=~f[2];
        });
        for(const r of middle){
            const u=a&~r[0],v=b&~r[1],w=c&~r[2];
            const count=pop(u)+pop(v)+pop(w);
            if(count-coarse>=worst)continue;
            let cover=0;
            for(const [q,cols] of debts){
                if(q>=n){cover++;continue;}
                let m=0;
                for(const f of cols){
                    m=Math.max(m,pop(u&f[0])+pop(v&f[1])+pop(w&f[2]));
                    if(m===Math.ceil(n/q))break;
                }
                cover+=m;
            }
            const rem=count-cover;
            worst=Math.min(worst,rem);
            if(rem<=0)unproved++;
        }
    }
    return [n,top,worst,unproved];
}
if(typeof module!=='undefined'&&require.main===module)console.log(audit(+process.argv[2],+process.argv[3]));
