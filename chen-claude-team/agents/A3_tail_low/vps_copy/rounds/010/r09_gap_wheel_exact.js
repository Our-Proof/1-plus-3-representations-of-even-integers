// Exact refinement of r09_gap_wheel.js on the unresolved base phases.
// Each remaining q excludes one residue class. Primes whose intersections
// have size <=1 are ordinary singletons, freely assignable to survivors.
function exactAudit(n,top){
    const small=[5,7,11,13], extra=17;
    const ps=[];for(let q=19;q<=top;q+=2){let ok=true;for(let p=3;p*p<=q;p+=2)if(q%p===0){ok=false;break;}if(ok)ps.push(q);}
    const W=small.reduce((a,b)=>a*b,1);
    const pop=x=>{x=x-((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24;};
    const count=a=>pop(a[0])+pop(a[1])+pop(a[2]);
    const intersect=(a,b)=>[a[0]&b[0],a[1]&b[1],a[2]&b[2]];
    const minus=(a,b)=>[a[0]&~b[0],a[1]&~b[1],a[2]&~b[2]];
    const classes=q=>{const m=Array.from({length:q},()=>[0,0,0]);for(let i=0;i<n;i++)m[i%q][i>>>5]|=1<<(i&31);return m;};
    const base=small.map(classes),mid=classes(extra),debts=ps.map(q=>[q,classes(q)]);
    const init=[0,0,0];for(let i=0;i<n;i++)init[i>>>5]|=1<<(i&31);
    const coarseCap=ps.reduce((a,q)=>a+Math.ceil(n/q),0);
    let unresolved=0,coverable=0,coarseMin=n,nodes=0;
    const examples=[];
    function cover(S,res,free){
        nodes++;
        let m=count(S);
        if(m<=free)return true;
        let total=free,best=-1,bestCost=Infinity,choices=null,newRes=[];
        // Each prime whose surviving classes have size <=1 can eliminate
        // any single element of S; move it into the exact singleton budget.
        for(const opts of res){
            let cap=0;
            const alive=[];
            for(const a of opts){const t=intersect(S,a),v=count(t);if(v){alive.push([t,v]);cap=Math.max(cap,v);}}
            if(cap<=1){free++;total++;continue;}
            total+=cap;
            newRes.push(alive.map(x=>x[0]));
            // Process most constrained group first. Include all choices;
            // inferior ones may be needed when maxima from different q overlap.
            const cost=alive.length/cap;
            if(cost<bestCost){best=newRes.length-1;bestCost=cost;choices=alive.sort((a,b)=>b[1]-a[1]);}
        }
        if(m<=free)return true;
        if(total<m||best<0)return false;
        newRes.splice(best,1);
        for(const [a,v] of choices){if(total-choices[0][1]+v<m)continue;if(cover(minus(S,a),newRes,free))return true;}
        return false;
    }
    for(let phase=0;phase<W;phase++){
        let S=init;
        small.forEach((q,i)=>{S=minus(S,base[i][phase%q]);});
        for(let a=0;a<17;a++){
            const U=minus(S,mid[a]);
            const [u,v,w]=U, nu=count(U);
            if(nu-coarseCap>0)continue;
            let upper=0;
            for(const [q,cs] of debts){
                if(q>=n){upper++;continue;}
                let cap=0;
                const max=Math.ceil(n/q);
                for(const f of cs){cap=Math.max(cap,pop(u&f[0])+pop(v&f[1])+pop(w&f[2]));if(cap==max)break;}
                upper+=cap;
            }
            coarseMin=Math.min(coarseMin,nu-upper);
            if(nu-upper>0)continue;
            const res=[];let capsum=0,free=0;
            for(const [q,classes] of debts){
                if(q>=n){capsum++;free++;continue;}
                let cap=0;const opts=[];
                for(const f of classes){const t=intersect(U,f),v=count(t);if(v){opts.push(t);cap=Math.max(cap,v);}}
                capsum+=cap;
                if(cap<=1)free++;else res.push(opts);
            }
            const rem=count(U)-capsum;
            coarseMin=Math.min(coarseMin,rem);
            if(rem>0)continue;
            unresolved++;
            if(cover(U,res,free)){coverable++;if(examples.length<3)examples.push([phase,a]);}
        }
    }
    return {n,top,coarseMin,unresolved,coverable,nodes,examples};
}
if(typeof module!=='undefined'&&require.main===module)console.log(exactAudit(+process.argv[2],+process.argv[3]));
