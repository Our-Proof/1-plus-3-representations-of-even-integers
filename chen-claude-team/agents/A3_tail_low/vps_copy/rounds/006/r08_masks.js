// Companion to adaptiveTriples, adding an exact coarser group-mask certificate.
function adaptiveMasks(input, options) {
    const edge=input.map(e=>e[0]), weight=input.map(e=>BigInt(e[1]));
    const ps=[], flags=new Uint8Array(edge.at(-1)+1);
    for(let p=2;p<flags.length;p++)if(!flags[p]){
        if(p>40000)ps.push(p);
        if(p*p<flags.length)for(let q=p*p;q<flags.length;q+=p) flags[q]=1;
    }
    const aux=[];for(let p=(options.basePrime||19)+1;p<=options.maxQ;p++) if(!flags[p])aux.push(p);
    // Smallest-factor endpoint groups; each cell can use a different lower Bonferroni sum.
    const groups=edge.map(t=>Math.floor((t-40000)/25000));
    const L=1+groups.at(-1);
    const ONE=1000000n;
    function contribution(d,lower,first){
        const g=Array(L).fill(0n),f=new Uint32Array(d);
        let j=0,hi=0;
        for(let i=0;i<edge.length;i++){
            while(j<ps.length&&ps[j]<=edge[i]) hi=Math.max(hi,++f[ps[j++]%d]);
            let v=hi;
            if(lower){v=f[1];for(let r=2;r<d;r++)v=Math.min(v,f[r]);}
            g[groups[i]]+=BigInt(v)*weight[i];
        }
        if(first)return g.reduce((a,b)=>a+b,0n);
        return g.map(x=>Number(lower?x/ONE:(x+ONE-1n)/ONE));
    }
    const whole=contribution(1,false,true);
    const si=aux.map(q=>contribution(q,true,false));
    const pi=aux.map(()=>[]);
    for(let i=0;i<aux.length;i++)for(let j=0;j<i;j++)
       pi[i][j]=pi[j][i]=contribution(aux[i]*aux[j],false,false);
    const ord=Array.from({length:L},(_,g)=>aux.map((q,i)=>i).sort((a,b)=>si[b][g]-si[a][g]));
    let modBase=1n;
    for(let p=2;p<=(options.basePrime||19);p++)if(!flags[p])modBase*=BigInt(p);
    const excluded=new Set(options.excluded||[]);
    const A=4000000000000000000n,B=4010000000000000000n;
    const maskBins={}; let cases=0;
    function gate(i,F,m){
        if((A+m-1n)/m>B/m)return;
        if(i===aux.length){
            const removed=F.map(j=>aux[j]);
            if(options.must&&!removed.includes(options.must))return;
            
            const key=removed.filter(p=>p!==options.must).slice(0,1).join()||'empty';
            const set=new Set(F);
            let saving=0;
            for(let g=0;g<L;g++){
                const chosen=[];
                for(const a of ord[g]){
                    if(set.has(a))continue;
                    let gain=si[a][g];
                    for(const b of chosen)gain-=pi[a][b][g];
                    if(gain>0){chosen.push(a);saving+=gain;}
                }
            }
            const val=whole-ONE*BigInt(saving);
            if(!maskBins[key]||val>maskBins[key][0])maskBins[key]=[val,removed];
            cases++;
            return;
        }
        if(aux[i]!==options.must)gate(i+1,F,m);
        if(!excluded.has(aux[i])){F.push(i);gate(i+1,F,m*BigInt(aux[i]));F.pop();}
    }
    gate(0,[],modBase);
    return {whole:String(whole),cases,maskBins:Object.fromEntries(Object.entries(maskBins).map(([k,[v,F]])=>[k,[String(v),F]]))};
}

function certifyProgression(edges,base) {
    const presets={
        17:{maxQ:89,excluded:[],floor:'11695580123710592',extra:{}},
        13:{maxQ:83,excluded:[17],floor:'10115773173122176',
            extra:{19:'11551487784633472',23:'11338785660454016',29:'11131216640033920',
                   31:'11080045504005248',37:'10959940945183872'}},
        11:{maxQ:83,excluded:[13],floor:'9478387025904768',extra:{17:'11003425797735552',19:'10860745257813120',
                23:'10649230206567552',29:'10441802027009152',31:'10390512854828160',
                37:'10269830791709824',41:'10208928250184832',43:'10182700067832960',
                47:'10136873234154624'}}
    };
    const preset=presets[base], answer=adaptiveMasks(edges,{...preset,basePrime:base});
    const four=21416841962n;
    const groups=Object.entries(answer.maskBins).map(([q,[upper,F]])=>{
        const lower=BigInt(preset.extra[q]||preset.floor);
        return {q,F,upper3:upper,lower:String(lower),margin:String(lower-BigInt(upper)-four)};
    });
    groups.sort((a,b)=>Number(BigInt(a.margin)-BigInt(b.margin)));
    return {base,options:preset,cases:answer.cases,four:String(four),groups};
}

if(typeof require!=='undefined' && require.main===module){
    const fs=require('node:fs'), edges=JSON.parse(fs.readFileSync(0,'utf8'));
    const base=Number(process.argv[2]||13);
    console.log(JSON.stringify(certifyProgression(edges,base),null,2));
}
