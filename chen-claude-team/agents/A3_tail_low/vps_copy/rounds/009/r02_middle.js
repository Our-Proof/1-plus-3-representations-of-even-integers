// Exact distributions of products of three real primes, retaining the true middle prime.
function middleMoments(power=4, extension=0, toy=false, mode=17) {
    if(mode!==17&&mode!==19)throw Error('supported conductors are 17 and 19');
    const per=mode-1, period=mode===17?240:180;
    const qs=[3,5,7,11,13,mode], dims=qs.map(q=>q-1), W=15015, L=W*mode;
    const S=dims.reduce((a,b)=>a*b,1),z=toy?19:5000,A=toy?12000000n:4000000000000000000n, bound=A-BigInt(z)-1n;
    function pow(a,n,p){let v=1;for(;n>0;n=Math.floor(n/2)){if(n%2)v=v*a%p;a=a*a%p;}return v;}
    function rationalPrime(p){for(let i=2;i*i<=p;i++)if(p%i===0)return false;return p>=2;}
    function modroot(p,n){for(let g=2;;g++){const u=pow(g,(p-1)/n,p);if([2,3,5].every(q=>n%q||pow(u,n/q,p)!==1))return u;}}
    function nthRoot(n,k){let lo=0n,hi=1n;while(hi**BigInt(k)<=n)hi*=2n;while(hi-lo>1n){const m=(lo+hi)/2n;if(m**BigInt(k)<=n)lo=m;else hi=m;}return Number(lo);}
    const X=nthRoot(bound,3), Cmax=2**power*X;
    const primes=[];
    for(let k=Math.ceil(3600000/period);primes.length<2;k++){let p=period*k+1;if(rationalPrime(p))primes.push(p);}
    const stride=[],powers=[null,null,new Int32Array(S),new Int32Array(S)];
    let s=1;
    for(const n of dims){stride.push(s);s*=n;}
    for(let k=2;k<=3;k++)for(let u=0;u<S;u++){
        let v=0;for(let i=0;i<dims.length;i++)v+=stride[i]*((k*Math.floor(u/stride[i]))%dims[i]);
        powers[k][u]=v;
    }
    const codes=qs.map((q,i)=>{
        const arr=new Int32Array(q).fill(-1),n=q-1;
        for(let g=2;g<q;g++){
            let u=1,j=0;for(;j<n;j++){if(j&&u===1)break;arr[u]=j;u=u*g%q;}
            if(j===n&&u===1)break;
        }
        return arr;
    });
    function code(x){
        let n=0;for(let i=0;i<qs.length;i++){const k=codes[i][x%qs[i]];if(k<0)return -1;n+=stride[i]*k;}
        return n;
    }
    const lut=new Int32Array(L);for(let i=0;i<L;i++)lut[i]=code(i);
    if(extension<0)return bracketMiddle({per,period,dims,stride,S,z,X,Cmax,bound,nthRoot,pow,modroot,rationalPrime,powers,lut,L,transform},-extension);
    if(extension)return extendMiddle({per,period,dims,stride,S,z,X,Cmax,bound,nthRoot,pow,modroot,rationalPrime,powers,lut,L,transform},extension);
    const low1=toy?Math.floor(X/3):500000,low2=toy?Math.floor(2*X/3):1000000;
    const cuts=new Set([z,low1,low2,X]);
    const outer=[];
    for(let clo=X;clo<Cmax;clo*=2){
        const chi=2*clo,y=nthRoot(bound/BigInt(chi),2);
        let blo=y;
        cuts.add(y);cuts.add(clo);cuts.add(chi);
        // The two smaller primes are both <= y; the middle prime is counted with equality permitted.
        outer.push({square:true,a:y,clo,chi});
        while(blo<clo){
            const bhi=Math.min(clo,2*blo);
            const a=Math.min(blo,Number(bound/(BigInt(bhi)*BigInt(chi))));
            if(a>z){cuts.add(a);cuts.add(blo);cuts.add(bhi);outer.push({square:false,a,blo,bhi,clo,chi});}
            blo=bhi;
        }
    }
    const endpoints=[...cuts].sort((a,b)=>a-b), bits=new Uint8Array(Cmax+1);
    for(let p=2;p*p<=Cmax;p++)if(!bits[p])for(let n=p*p;n<=Cmax;n+=p)bits[n]=1;
    const freq=new Uint32Array(S),prefix={},totals={},maxima={};
    let j=z+1,total=0;
    for(const x of endpoints){
        for(;j<=x;j++)if(!bits[j]){const i=lut[j%L];if(i<0)throw Error('nonunit prime');freq[i]++;total++;}
        prefix[x]=freq.slice();totals[x]=total;maxima[x]=freq.reduce((a,b)=>Math.max(a,b),0);
    }
    function transform(input,p,omega,inverse){
        const v=Float64Array.from(input);
        for(let i=0;i<dims.length;i++){
            const n=dims[i],step=stride[i],block=n*step;
            const root=pow(omega,(inverse?period-1:1)*(period/n),p),mul=new Float64Array(n*n);
            for(let a=0;a<n;a++)for(let b=0;b<n;b++)mul[a*n+b]=pow(root,(a*b)%n,p);
            const tmp=new Float64Array(n);
            for(let base=0;base<S;base+=block)for(let off=0;off<step;off++){
                const start=base+off;
                for(let a=0;a<n;a++){
                    let acc=0;
                    for(let b=0;b<n;b++)acc+=v[start+b*step]*mul[a*n+b];
                    tmp[a]=acc%p;
                }
                for(let a=0;a<n;a++)v[start+a*step]=tmp[a];
            }
        }
        if(inverse){const u=pow(S,p-2,p);for(let i=0;i<S;i++)v[i]=v[i]*u%p;}
        return v;
    }
    const ncube=totals[X];
    let theoretical=ncube*ncube*maxima[X],represented=BigInt(ncube)*BigInt(ncube+1)*BigInt(ncube+2)/6n;
    for(const row of outer){
        const na=totals[row.a],nb=row.square?na:totals[row.bhi]-totals[row.blo];
        theoretical+=na*nb*maxima[row.chi];
        const np=BigInt(totals[row.chi]-totals[row.clo]);
        represented+=row.square?BigInt(na)*BigInt(na+1)*np/2n:BigInt(na)*BigInt(nb)*np;
    }
    if(theoretical>=primes[0]*primes[1]||per*primes[1]**2>=2**53||represented>=2n**53n)throw Error('exact number bounds');
    const residues=[];
    for(const p of primes){
        const omega=modroot(p,period),f={};
        for(const x of endpoints)f[x]=transform(prefix[x],p,omega,false);
        const inv2=pow(2,p-2,p),inv6=pow(6,p-2,p);
        const outputs=[new Float64Array(S),new Float64Array(S),new Float64Array(S),new Float64Array(S)];
        for(let i=0;i<S;i++){
            let cum0=0;
            for(let k=0;k<3;k++){
                const t=[low1,low2,X][k],h=f[t][i],s2=f[t][powers[2][i]],s3=f[t][powers[3][i]];
                const h2=h*h%p, pair=((h2+s2)%p)*inv2%p;
                const triple=((h2*h%p+3*(h*s2%p)+2*s3)%p)*inv6%p;
                const cum=(triple+pair*((f[X][i]+p-h)%p))%p;
                outputs[k][i]=(cum+p-cum0)%p;cum0=cum;
            }
            let out=0;
            for(const row of outer){
                const a=f[row.a][i];
                const two=row.square?((a*a%p+f[row.a][powers[2][i]])%p)*inv2%p:
                    a*((f[row.bhi][i]+p-f[row.blo][i])%p)%p;
                const c=(f[row.chi][i]+p-f[row.clo][i])%p;
                out=(out+two*c)%p;
            }
            outputs[3][i]=out;
        }
        residues.push(outputs.map(h=>transform(h,p,omega,true)));
    }
    const p=primes[0],q=primes[1],inv=pow(p,q-2,q),phiw=S/per,all=[];
    for(let k=0;k<4;k++){
        const out=new Float64Array(S);
        for(let i=0;i<S;i++){
            const x=residues[0][k][i],y=residues[1][k][i];
            out[i]=x+p*(((y-x+q)*inv)%q);
            if(out[i]>theoretical)throw Error('CRT range');
        }
        all.push(out);
    }
    const combined=new Float64Array(S);
    for(let i=0;i<S;i++)combined[i]=all.reduce((n,v)=>n+v[i],0);
    if(toy){
        const bp=[];for(let v=z+1;v<=Cmax;v++)if(!bits[v])bp.push(v);
        const brute=Array.from({length:4},()=>new Uint32Array(S));
        for(let k=0;k<bp.length;k++)for(let h=0;h<=k;h++)for(let g=0;g<=h;g++){
            const a=bp[g],b=bp[h],c=bp[k];
            let part=-1;
            if(c<=X)part=b<=low1?0:b<=low2?1:2;
            else if(outer.some(t=>c>t.clo&&c<=t.chi&&(t.square?b<=t.a:a<=t.a&&b>t.blo&&b<=t.bhi)))part=3;
            if(part>=0)brute[part][code(a*b*c)]++;
        }
        for(let k=0;k<4;k++)for(let i=0;i<S;i++)if(brute[k][i]!==all[k][i])throw Error('small direct triple mismatch');
    }
    all.push(combined);
    const mass=combined.reduce((a,b)=>a+b,0);
    if(BigInt(mass)!==represented)throw Error('wrong orbit totals');
    const target=2n*1414213573n**2n, ncode=code(Number(target%BigInt(L)));
    function analyze(v){
        const pop=v.reduce((a,b)=>a+b,0),out=v.slice();
        // At each wheel prime exclude the residue equal to N's unit residue.
        for(let i=0;i<5;i++){
            const n=dims[i],st=stride[i],bl=st*n;
            for(let j=0;j<S;j+=bl)for(let off=0;off<st;off++){
                let sum=0;for(let k=0;k<n;k++)sum+=out[j+off+k*st];
                for(let k=0;k<n;k++)out[j+off+k*st]=sum-out[j+off+k*st];
            }
        }
        let lo=Infinity,hi=-Infinity,eligibleLo=Infinity,eligibleHi=0,specific=null,squareMax=0n;
        for(let s=0;s<phiw;s++){
            let t=0;for(let r=0;r<per;r++)t+=out[s+r*phiw];
            eligibleLo=Math.min(eligibleLo,t);eligibleHi=Math.max(eligibleHi,t);
            let sq=0n;
            for(let r=0;r<per;r++){
                const val=per*out[s+r*phiw]-t;lo=Math.min(lo,val);hi=Math.max(hi,val);
                sq+=BigInt(val)**2n;
                if(s+r*phiw===ncode)specific=[t,out[ncode],val];
            }
            if(sq>squareMax)squareMax=sq;
        }
        return {actual:pop,wheel_min:eligibleLo,wheel_max:eligibleHi,['delta'+per+'_min']:lo,['delta'+per+'_max']:hi,['max_sum_delta'+per+'_squares']:String(squareMax),specific};
    }
    return {z,X,Cmax,cuts:endpoints.length,blocks:outer.length,modulus:L,transform_primes:primes,crt_upper:theoretical,represented:String(represented),target:String(target),parts:all.map(analyze)};
}
if(typeof require!=='undefined' && require.main===module)console.log(JSON.stringify(middleMoments(Number(process.argv[2]||4),Number(process.argv[3]||0),process.argv[4]==="toy",Number(process.argv[5]||17))));

function extendMiddle(env,den) {
    const {per,period,dims,stride,S,z,Cmax,bound,nthRoot,pow,modroot,rationalPrime,powers,lut,L,transform}=env;
    const cut=new Set([z]),bins=[];
    const last=Number(bound/(BigInt(z+1)**2n));
    let nrect=0;
    for(let lo=Cmax;lo<last;){
        const hi=Math.min(last,lo+Math.floor(lo/den)),y=nthRoot(bound/BigInt(hi),2);
        if(y<=z)break;
        const rect=[{sq:true,a:y}];cut.add(y);
        let bl=y;const top=Math.min(lo,Number(bound/(BigInt(hi)*BigInt(z+1))));
        while(bl<top){
            const bh=Math.min(top,bl+Math.floor(bl/den)),a=Math.min(bl,Number(bound/(BigInt(hi)*BigInt(bh))));
            if(a>z){rect.push({sq:false,a,bl,bh});cut.add(a);cut.add(bl);cut.add(bh);}
            bl=bh;
        }
        nrect+=rect.length;bins.push({lo,hi,rect});lo=hi;
    }
    const edges=[...cut].sort((a,b)=>a-b),nmax=edges.at(-1),bits=new Uint8Array(nmax+1);
    for(let p=2;p*p<=nmax;p++)if(!bits[p])for(let n=p*p;n<=nmax;n+=p)bits[n]=1;
    let p=period*Math.ceil(16560000/period)+1;while(!rationalPrime(p))p+=period;
    const omega=modroot(p,period),inv2=pow(2,p-2,p);
    if(per*p*p>=2**53)throw Error('non-exact dot products');
    const freq=new Uint32Array(S),T={},pop={},max={};let j=z+1,total=0;
    for(const x of edges){
        for(;j<=x;j++)if(!bits[j]){freq[lut[j%L]]++;total++;}
        T[x]=Uint32Array.from(transform(freq,p,omega,false));
        pop[x]=total;max[x]=freq.reduce((a,b)=>Math.max(a,b),0);
    }
    const rows=[];
    for(const {lo,hi,rect} of bins){
        let reference=0,upper=0;
        const sum=new Float64Array(S);
        for(const {sq,a,bl,bh} of rect){
            const n=pop[a];
            reference+=sq?n*(n+1)/2:n*(pop[bh]-pop[bl]);
            // Bound every individual coefficient from the maximum population of a residue in one factor.
            upper+=sq?n*max[a]:Math.min(n*max[bh],(pop[bh]-pop[bl])*max[a]);
            for(let i=0;i<S;i++){
                const v=T[a][i];
                const term=sq?((v*v%p+T[a][powers[2][i]])%p)*inv2%p:v*((T[bh][i]+p-T[bl][i])%p)%p;
                sum[i]=(sum[i]+term)%p;
            }
        }
        if(upper>=p)throw Error('single modulus insufficient '+upper);
        const prod=transform(sum,p,omega,true);
        if(prod.reduce((a,b)=>a+b,0)!==reference)throw Error('population identity');
        for(let d=0;d<5;d++){
            const n=dims[d],st=stride[d],block=n*st;
            for(let j=0;j<S;j+=block)for(let t=0;t<st;t++){
                let count=0;for(let k=0;k<n;k++)count+=prod[j+t+k*st];
                for(let k=0;k<n;k++)prod[j+t+k*st]=count-prod[j+t+k*st];
            }
        }
        let low=Infinity,high=0,devmin=Infinity,devmax=-Infinity;
        for(let v=0;v<S/per;v++){
            let wheel=0;for(let r=0;r<per;r++)wheel+=prod[v+r*S/per];
            for(let r=0;r<per;r++){
                const entry=prod[v+r*S/per];low=Math.min(low,entry);high=Math.max(high,entry);
                devmin=Math.min(devmin,per*entry-wheel);devmax=Math.max(devmax,per*entry-wheel);
            }
        }
        rows.push({lo,hi,blocks:rect.length,untwisted_pairs:reference,cell_upper:upper,allowed_min:low,allowed_max:high,['delta'+per+'_min']:devmin,['delta'+per+'_max']:devmax});
    }
    return {den,p,forward:edges.length,inverse:bins.length,blocks:nrect,rows};
}

function bracketMiddle(env,den) {
    const {per,period,dims,stride,S,z,X,bound,nthRoot,pow,modroot,rationalPrime,powers,lut,L,transform}=env;
    const top=4010000000000000000n-1n,last=Number(top/BigInt(z+1)**2n),maxB=nthRoot(top/BigInt(z+1),2);
    const edges=new Set([z]),bins=[];
    function regions(lo,hi,inner){
        const h=inner?bound/BigInt(hi):top/BigInt(lo+1);
        const max=Math.min(maxB,inner?lo:hi,Number(h/BigInt(z+1)));
        const y=Math.min(max,nthRoot(h,2));
        if(y<=z)return [];
        const r=[{a:y,sq:true}];edges.add(y);
        let b=y;
        while(b<max){
            const u=Math.min(max,b+Math.floor(b/den));
            const a=Math.min(b,Number(h/BigInt(inner?u:b+1)));
            if(a>z){r.push({a,sq:false,b,u});edges.add(a);edges.add(b);edges.add(u);}
            b=u;
        }
        return r;
    }
    for(let lo=X;lo<last;){
        const hi=Math.min(last,lo+Math.floor(lo/den));
        const out=regions(lo,hi,false),ins=regions(lo,hi,true);
        if(!out.length)break;
        bins.push({lo,hi,out,ins});lo=hi;
    }
    let p=period*Math.ceil(16560000/period)+1;while(!rationalPrime(p))p+=period;
    const omega=modroot(p,period),inv2=pow(2,p-2,p);
    if(per*p*p>=2**53)throw Error('field dot bound');
    const ends=[...edges].sort((a,b)=>a-b),maxX=ends.at(-1),bits=new Uint8Array(maxX+1);
    for(let q=2;q*q<=maxX;q++)if(!bits[q])for(let v=q*q;v<=maxX;v+=q)bits[v]=1;
    const freq=new Uint32Array(S),T={},tot={},max={};
    let j=z+1,n=0;
    for(const x of ends){
        for(;j<=x;j++)if(!bits[j]){freq[lut[j%L]]++;n++;}
        T[x]=Uint32Array.from(transform(freq,p,omega,false));tot[x]=n;max[x]=freq.reduce((a,b)=>Math.max(a,b),0);
    }
    function counts(rect){
        const f=new Float64Array(S);let bound=0,total=0;
        for(const {a,sq,b,u} of rect){
            const na=tot[a],nb=sq?na:tot[u]-tot[b];
            bound+=sq?na*max[a]:Math.min(na*max[u],nb*max[a]);
            total+=sq?na*(na+1)/2:na*nb;
            for(let i=0;i<S;i++){
                const x=T[a][i],v=sq?((x*x%p+T[a][powers[2][i]])%p)*inv2%p:x*((T[u][i]+p-T[b][i])%p)%p;
                f[i]=(f[i]+v)%p;
            }
        }
        if(bound>=p)throw Error('one-field range: '+bound);
        const product=transform(f,p,omega,true);
        if(product.reduce((a,b)=>a+b,0)!==total)throw Error('pair count sum');
        for(let d=0;d<5;d++){const n=dims[d],st=stride[d],block=st*n;
            for(let k=0;k<S;k+=block)for(let j=0;j<st;j++){
                let v=0;for(let t=0;t<n;t++)v+=product[k+j+t*st];
                for(let t=0;t<n;t++)product[k+j+t*st]=v-product[k+j+t*st];
            }
        }
        return product;
    }
    const rows=[];
    for(const {lo,hi,out,ins} of bins){
        const a=counts(out),b=counts(ins);
        let defect=-Infinity,negative=-Infinity;
        for(let s=0;s<S/per;s++){
            let outer=0,inner=0;for(let r=0;r<per;r++){outer+=a[s+r*S/per];inner+=b[s+r*S/per];}
            for(let r=0;r<per;r++){
                const i=s+r*S/per;
                if(a[i]<b[i])throw Error('inner exceeds outer in one true class');
                defect=Math.max(defect,outer-a[i]-(per-1)*b[i]);
                negative=Math.max(negative,-inner+b[i]+(per-1)*a[i]);
            }
        }
        rows.push({lo,hi,outer_rect:out.length,inner_rect:ins.length,['max_M_minus_'+per+'cell']:defect,['max_'+per+'cell_minus_M']:negative});
    }
    return {den,X,forward:ends.length,p,rows};
}
