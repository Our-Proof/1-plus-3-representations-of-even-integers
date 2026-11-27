// Exact AP collision moments for a true first-prime prefix and a true middle-prime bin.
function collisionRows(h,db=32,dc=64,toy=false,da=128) {
    const Q=h===1?[3,5,7,11,13]:[3,5,7,11,13,h],nmods=1<<Q.length;
    const W=15015,z=toy?31:5000,H=toy?120000000n:(h===1?4009999999999999999n:3999999999999994999n);
    let maxB=Math.floor(Math.sqrt(Number(H/BigInt(z+1))));
    while(BigInt(maxB+1)**2n*BigInt(z+1)<=H)maxB++;
    while(BigInt(maxB)**2n*BigInt(z+1)>H)maxB--;
    const top=Number(H/(BigInt(z+1)**2n));
    function grid(max,den){
        const e=[z];while(e.at(-1)<max)e.push(Math.min(max,e.at(-1)+Math.max(1,Math.floor(e.at(-1)/den))));
        return e;
    }
    const be=grid(maxB,db),ce=grid(top,dc);
    let maxA=Math.floor(Math.cbrt(Number(H)));
    while(BigInt(maxA+1)**3n<=H)maxA++;while(BigInt(maxA)**3n>H)maxA--;
    const ae=Array.from(new Set([...grid(maxA,da),...be.filter(x=>x<=maxA)])).sort((a,b)=>a-b);
    const cut=Array.from(new Set([...ae,...be,...ce.filter(v=>v<=maxB)])).sort((a,b)=>a-b);
    const sieve=new Uint8Array(maxB+1);
    for(let p=2;p*p<=maxB;p++)if(!sieve[p])for(let r=p*p;r<=maxB;r+=p)sieve[r]=1;
    const primes=[];for(let n=2;n<=maxB;n++)if(!sieve[n])primes.push(n);
    const field=Q.reduce((a,p)=>a*(p-1),1);
    const mod=[],phi=[],factor=[];
    for(let m=0;m<nmods;m++){
        let d=1,f=1,c=1485;
        for(let i=0;i<Q.length;i++)if(m&(1<<i)){d*=Q[i];f*=Q[i]-1;if(i<5)c/=Q[i]-2;}
        mod.push(d);phi.push(f);factor.push(c);
    }
    const hist=mod.map(n=>new Uint32Array(n)),local=mod.map(n=>new Uint32Array(n)),stamp=mod.map(n=>new Uint16Array(n));
    const sa=new Float64Array(nmods),sb=new Float64Array(nmods);
    function moments(squares){
        const e=Array.from(squares,(a,i)=>a*phi[i]);
        for(let b=1;b<nmods;b*=2)for(let m=0;m<nmods;m++)if(m&b)e[m]-=e[m^b];
        return e.map(v=>{
            if(v<0||!Number.isSafeInteger(v))throw Error('invalid primitive character energy');
            let r=Math.floor(Math.sqrt(v));while(r*r<v)r++;while(r&&(r-1)*(r-1)>=v)r--;return r;
        });
    }
    const bset=new Set(be),aset=new Set(ae),pi={},rootA=[],rootB=[],A=[],B=[],amax=[],bmax=[];
    const units=[];
    if(h===1)for(let r=0;r<W;r++)if(Q.every(q=>r%q)){
        let pos=0,st=1;for(const q of Q){pos+=st*(r%q-1);st*=q-1;}units.push([r,pos]);
    }
    function wheelMax(v,s,epoch){
        const u=new Uint32Array(5760);
        for(const [r,i] of units)u[i]=!s||s[r]===epoch?v[r]:0;
        let step=1;
        for(const q of Q){const n=q-1,bl=n*step;
            for(let j=0;j<5760;j+=bl)for(let k=0;k<step;k++){
                let sum=0;for(let a=0;a<n;a++)sum+=u[j+k+a*step];
                for(let a=0;a<n;a++)u[j+k+a*step]=sum-u[j+k+a*step];
            }
            step=bl;
        }
        return u.reduce((a,b)=>Math.max(a,b),0);
    }
    let n=0;while(n<primes.length&&primes[n]<=z)n++;
    const base=n;let epoch=1,old=n;
    for(const x of cut){
        while(n<primes.length&&primes[n]<=x){
            const p=primes[n++];
            for(let m=0;m<nmods;m++){
                const v=p%mod[m],a=hist[m],b=local[m],s=stamp[m];
                sa[m]+=2*a[v]+1;a[v]++;
                if(s[v]!==epoch){b[v]=0;s[v]=epoch;}
                sb[m]+=2*b[v]+1;b[v]++;
            }
        }
        pi[x]=n;
        if(aset.has(x)){A.push(n-base);rootA.push(moments(sa));if(h===1)amax.push(wheelMax(hist[nmods-1]));}
        if(bset.has(x)){
            B.push(n-old);rootB.push(moments(sb));
            if(h===1)bmax.push(wheelMax(local[nmods-1],stamp[nmods-1],epoch));epoch++;if(epoch>=65536)throw Error('epoch overflow');old=n;sb.fill(0);
        }
    }
    const cache=new Map();
    function pair(i,j){
        const id=i*be.length+j;if(cache.has(id))return cache.get(id);
        let cost=0;
        for(let m=1;m<nmods;m++)cost+=factor[m]*rootA[i][m]*rootB[j][m];
        const numerator=1485*A[i]*B[j]+(h===1?cost:-cost);
        if(!Number.isSafeInteger(cost)||!Number.isSafeInteger(numerator))throw Error('nonintegral collision bound');
        const ans=h===1?Math.min(Number(BigInt(numerator)/BigInt(field)),amax[i]*B[j],bmax[j]*A[i]):(numerator>0?Number((BigInt(numerator)+BigInt(field)-1n)/BigInt(field)):0);cache.set(id,ans);return ans;
    }
    function upper(a,x){
        let lo=0,hi=a.length;
        while(lo<hi){const k=(lo+hi)>>1;if(a[k]<=x)lo=k+1;else hi=k;}return lo;
    }
    const diag=B.map((v,j)=>{
        let e=0;for(let m=1;m<nmods;m++)e+=factor[m]*rootB[j][m]**2;
        const n=1485*v*v+(h===1?e+field*v:-e),den=2*field;if(!Number.isSafeInteger(n))throw Error('diagonal range');
        return h===1?Number(BigInt(n)/BigInt(den)):(n>0?Number((BigInt(n)+BigInt(den)-1n)/BigInt(den)):0);
    });
    const rows=[];
    for(let t=1;t<ce.length;t++){
        const clo=ce[t-1],chi=ce[t],d=H/BigInt(h===1?clo+1:chi);
        const cap=Math.min(h===1?chi:clo,Number(d/BigInt(z+1)),maxB);
        const last=h===1?Math.min(be.length-1,upper(be,cap-1)):upper(be,cap)-1;
        let per=0,nop=0;
        for(let j=1;j<=last;j++){
            const am=Math.min(maxA,be[j-1],Number(d/BigInt(h===1?be[j-1]+1:be[j])));
            const i=h===1?Math.min(ae.length-1,upper(ae,am-1)):upper(ae,am)-1;
            if(i>=0){per+=pair(i,j);nop+=A[i]*B[j];}
            if(h===1?(BigInt(be[j-1]+1)**2n<=d&&be[j-1]<maxA):BigInt(be[j])**2n<=d){per+=diag[j];nop+=B[j]*(B[j]+1)/2;}
        }
        if(!Number.isSafeInteger(nop))throw Error('pair mass overflows');
        rows.push([clo,chi,per,pi[clo]??-1,pi[chi]??-1,nop]);
    }
    // Independent check of short toy bins for every actually occurring target unit.
    if(toy){
        for(let j=1;j<Math.min(be.length,12);j++)for(let i=0;i<Math.min(ae.length,12)&&ae[i]<=be[j-1];i++){
            const lower=pair(i,j),aa=primes.filter(p=>p>z&&p<=ae[i]),bb=primes.filter(p=>p>be[j-1]&&p<=be[j]);
            for(let N=1;N<=80;N++)if(Q.every(p=>N%p)){
                let actual=0;for(const a of aa)for(const b of bb){const m=a*b;if((h===1||(m-N)%h===0)&&Q.slice(0,5).every(p=>(N-m)%p))actual++;}
                if(h===1?actual>lower:actual<lower)throw Error('toy pair bound fails');
            }
        }
    }
    return {h,db,dc,da,toy,prime_limit:maxB,bins:be.length-1,pair_combinations:cache.size,rows};
}
if(typeof require!=='undefined'&&require.main===module)console.log(JSON.stringify(collisionRows(Number(process.argv[2]||17),Number(process.argv[3]||32),Number(process.argv[4]||64),process.argv[5]==='toy',Number(process.argv[6]||128))));
