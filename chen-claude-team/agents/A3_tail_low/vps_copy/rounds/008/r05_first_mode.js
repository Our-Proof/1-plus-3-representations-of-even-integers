// Exact prefix supremum for the first unremoved auxiliary prime r.
// The argument is the array of upper endpoints for the actual smallest factor.
function firstMode(edges,r,trackDeficit=false) {
    const W=15015, units=[], ok=new Uint8Array(W), id=new Int32Array(W);
    for(let v=1;v<W;v++) if(v%3 && v%5 && v%7 && v%11 && v%13){
        id[v]=units.length;units.push(v);ok[v]=1;
    }
    const allowed=Array.from({length:units.length},()=>new Uint16Array(1485));
    for(let i=0;i<units.length;i++){
        const row=allowed[i];let cursor=0;
        for(let j=0;j<units.length;j++) if(ok[(W+units[i]-units[j])%W])row[cursor++]=j;
        if(cursor!==row.length) throw Error('base CRT population');
    }
    const top=edges.at(-1), composite=new Uint8Array(top+1);
    for(let p=2;p*p<=top;p++) if(!composite[p])
        for(let j=p*p;j<=top;j+=p) composite[j]=1;
    const total=new Int32Array(units.length), sq=new Float64Array(units.length);
    const hist=new Int32Array(units.length*r), out=[];
    const lowest=new Int32Array(units.length), ties=new Int32Array(units.length).fill(r-1);
    let next=3001,high=0,deficit=0;
    for(const e of edges){
        while(next<=e) {
            const a=next++;
            if(composite[a])continue;
            const residue=a%r;
            if(!residue)throw Error('r exceeds roughness cutoff');
            for(const t of allowed[id[a%W]]){
                const n=total[t]+=1;
                const old=hist[t*r+residue]++;
                if(trackDeficit && old===lowest[t] && --ties[t]===0) {
                    const m=++lowest[t];
                    let tie=0;
                    for(let j=1;j<r;j++) if(hist[t*r+j]===m) ++tie;
                    ties[t]=tie;
                }
                if(trackDeficit) deficit=Math.max(deficit,n-(r-1)*lowest[t]);
                const a2=sq[t]+=2*old+1;
                const v=r*((r-1)*a2-n*n);
                if(v>high) high=v;
            }
        }
        let bound=Math.ceil(Math.sqrt(high/(r-1)));
        if(bound*bound*(r-1)<high)++bound;
        out.push(trackDeficit?[bound,deficit]:bound);
    }
    return out;
}

function baseWheelMax(edges,z){
    const W=15015, units=[],ok=new Uint8Array(W),id=new Int32Array(W);
    for(let u=1;u<W;u++) if(u%3&&u%5&&u%7&&u%11&&u%13){
        id[u]=units.length;units.push(u);ok[u]=1;
    }
    const allowed=Array.from({length:units.length},()=>new Uint16Array(1485));
    for(let i=0;i<units.length;i++){
        let j=0;for(let t=0;t<units.length;t++)if(ok[(W+units[i]-units[t])%W])allowed[i][j++]=t;
        if(j!==1485)throw Error('wrong CRT population');
    }
    const top=edges.at(-1),flags=new Uint8Array(top+1),counts=new Int32Array(units.length);
    for(let p=2;p*p<=top;p++)if(!flags[p])for(let n=p*p;n<=top;n+=p)flags[n]=1;
    let n=z+1,maximum=0;
    return edges.map(x=>{
        for(;n<=x;n++)if(!flags[n])
            for(const t of allowed[id[n%W]])maximum=Math.max(maximum,++counts[t]);
        return maximum;
    });
}
