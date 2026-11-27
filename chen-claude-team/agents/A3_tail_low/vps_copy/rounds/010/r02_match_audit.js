// Verify the submitted first incidence and construct independent secondary certificates.
function audit(base64,from=0,to=5760) {
    const W=15015,Q=101*W,D=108763933;
    function gcd(a,b){while(b){const c=a%b;a=b;b=c;}return a;}
    const alphabet='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/';
    const ps=[];
    for(let i=1;i<W;i++)if(gcd(W,i)===1)ps.push(i);
    if(ps.length!==5760||base64.length!==ps.length*13*4)throw Error('incidence length');
    const triples=new Int32Array(ps.length*13);
    for(let i=0;i<triples.length;i++){
        let n=0;
        for(let j=0;j<4;j++){const v=alphabet.indexOf(base64[4*i+j]);if(v<0)throw Error('bad encoding');n=64*n+v;}
        triples[i]=n;
    }
    const slots=new Int32Array(5*W);
    slots.fill(-1);
    for(let k=0;k<ps.length;k++){
        const encountered=new Set();
        for(let j=0;j<13;j++){
            const key=triples[13*k+j],s=Math.floor(key/5),t=ps[k];
            if(key>=5*W||slots[key]>=0||encountered.has(s)||gcd((s-t+W)%W,W)!==1)throw Error('invalid first assignment');
            slots[key]=t;encountered.add(s);
        }
    }
    // One global odd-only sieve, followed by direct random access along each CRT class.
    const odds=new Uint8Array((D+1)/2);
    odds[0]=1;
    for(let p=3;p*p<=D;p+=2)if(!odds[(p-1)/2]){
        for(let k=(p*p-1)/2;k<odds.length;k+=p)odds[k]=1;
    }
    const least=new Uint32Array(Q),steps=new Uint32Array(Q),rescues=new Uint16Array(Q);
    let sumValid=0,maxLeast=0;
    for(let r=1;r<Q;r++)if(gcd(r,Q)===1){
        let p=r%2?r:r+Q;
        while(p<=D&&odds[(p-1)/2])p+=2*Q;
        if(p>D)throw Error('missing primary');
        least[r]=p;sumValid++;maxLeast=Math.max(p,maxLeast);
        for(let k=1,v=p+2*Q;v<=D;k++,v+=2*Q)if(!odds[(v-1)/2]){
            if(k<=31)steps[r]|=1<<(k-1);
            const b=(17-(2*W*k)%17)%17;
            if(b)rescues[r]|=1<<(b-1);
        }
    }
    if(sumValid!==576000||maxLeast!==D)throw Error('least-prime table');
    const types=[[16,16],[18,13],[22,10],[28,7],[30,7],[31,6]];
    const aggregate=types.map(()=>({passed:0,shortest:260,max_layers:0,selected:0}));
    const assigned=new Uint8Array(W*101);
    let inv=0;while((W*inv)%101!==1)inv++;
    function match(rows,colors,copies,is17){
        const adj=Array.from({length:colors},()=>[]);
        // A different deterministic traversal from the generator, ordering slots by
        // adjacency scarcity and rows by the cyclic permutation 97*i+19 modulo 260.
        for(let j=0;j<260;j++){
            const row=(97*j+19)%260,mask=(is17?rescues:steps)[rows[row]];
            for(let c=0;c<colors;c++)if(mask&(1<<c))adj[c].push(row);
        }
        const degrees=adj.map(v=>v.length),order=Array.from(adj.keys()).sort((a,b)=>degrees[a]-degrees[b]||a-b);
        const left=order.flatMap(c=>Array(copies).fill(c));
        const mateRow=new Int16Array(260).fill(-1),mateSlot=new Int16Array(left.length).fill(-1);
        const dist=new Int16Array(left.length),queue=new Int16Array(left.length);
        let size=0,layers=0;
        while(size<left.length){
            let head=0,tail=0,goal=left.length+1;dist.fill(-1);
            for(let i=0;i<left.length;i++)if(mateSlot[i]<0){queue[tail++]=i;dist[i]=0;}
            while(head<tail){
                const i=queue[head++];
                if(dist[i]>=goal)continue;
                for(const r of adj[left[i]]){
                    const k=mateRow[r];
                    if(k<0)goal=dist[i]+1;
                    else if(dist[k]<0){dist[k]=dist[i]+1;queue[tail++]=k;}
                }
            }
            if(goal>left.length)throw Error('failed Hall matching');
            function dfs(i){
                for(const r of adj[left[i]]){
                    const k=mateRow[r];
                    if((k<0&&dist[i]+1===goal)||(k>=0&&dist[k]===dist[i]+1&&dfs(k))){
                        mateSlot[i]=r;mateRow[r]=i;return true;
                    }
                }
                dist[i]=-1;return false;
            }
            let count=0;
            for(let i=0;i<left.length;i++)if(mateSlot[i]<0&&dfs(i))count++;
            if(!count)throw Error('no shortest augmenting path');
            size+=count;layers++;
        }
        // Verify the final matching by a fresh primality lookup of a genuine witness.
        const unique=new Set();const per=new Uint16Array(colors);
        for(let i=0;i<left.length;i++){
            const r=mateSlot[i],c=left[i]+1;
            if(r<0||unique.has(r)||mateRow[r]!==i)throw Error('collision');
            unique.add(r);per[c-1]++;
            const d1=least[rows[r]];
            if(is17){
                let ok=false;
                for(let v=d1+2*Q;v<=D;v+=2*Q)if((d1-v-101*c)%17===0&&!odds[(v-1)/2]){ok=true;break;}
                if(!ok)throw Error('invalid residue-17 witness');
            }else{
                const v=d1+2*Q*c;
                if(v>D||odds[(v-1)/2])throw Error('invalid prime shift');
            }
        }
        if(per.some(n=>n!==copies))throw Error('multiplicity');
        return [Math.min(...degrees),layers,size];
    }
    for(let k=from;k<to;k++){
        const t=ps[k],rows=[];
        for(let j=0;j<13;j++){
            const key=triples[13*k+j],s=Math.floor(key/5),slot=key%5,a=(s-t+W)%W;
            for(let e=0;e<20;e++){
                const r=1+slot+5*e;
                const cls=a+W*((((r-a)*inv)%101+101)%101);
                if(assigned[s*101+r]++||least[cls]===0||cls%101!==r||cls%W!==a)throw Error('ambiguous CRT decoder');
                rows.push(cls);
            }
        }
        if(rows.length!==260)throw Error('row number');
        for(let j=0;j<types.length;j++){
            const [degree,layers,size]=match(rows,...types[j],j===0);
            const a=aggregate[j];a.passed++;a.shortest=Math.min(degree,a.shortest);
            a.max_layers=Math.max(layers,a.max_layers);a.selected+=size;
        }
    }
    return {from,to,primary_rows:13*20*(to-from),unit_classes:sumValid,max_least:maxLeast,types,aggregate};
}
if(typeof require!=='undefined'&&require.main===module){
    const fs=require('fs'),path=require('path');
    const input=fs.readFileSync(path.join(__dirname,'r02_primary_rows.b64'),'utf8').trim();
    console.log(JSON.stringify(audit(input,Number(process.argv[2]||0),Number(process.argv[3]||5760))));
}
