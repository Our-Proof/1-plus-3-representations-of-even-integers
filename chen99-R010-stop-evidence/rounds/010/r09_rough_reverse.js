// Independent exact high-Omega enumeration: fix the 10th ordered prime first,
// in descending order. Then enumerate the first nine factors with an explicit
// product. Test the entire (necessarily prime/P2) residual by its own sieve.
function reverseAudit(){
    const M=118098,U=118097n**4n,L=4000000000000000000n-160000000n,W=157000000n;
    const lowerPrime=37,maxTail=Number(U/(37n**10n));
    if(maxTail>=M/2||37n**13n<=U)throw Error('wrong residual bound');
    const spf=new Uint16Array(maxTail+1);
    for(let p=2;p*p<=maxTail;p++)if(!spf[p])for(let m=p*p;m<=maxTail;m+=p)if(!spf[m])spf[m]=p;
    const primes=[];
    for(let p=37;p<=maxTail;p++)if(!spf[p]&&BigInt(p)*BigInt(p)*37n**9n<=U)primes.push(p);
    const inv=new Int32Array(M);
    for(let a=1;a<M;a++)if(a%2&&a%3){let r=a,t=M,x=1,y=0;while(t){const q=Math.floor(r/t);[r,t]=[t,r-q*t];[x,y]=[y,x-q*y];}if(r!==1)throw Error('inverse');inv[a]=(x%M+M)%M;}
    const pbig=primes.map(BigInt),pw=Array.from({length:10},(_,i)=>pbig.map(p=>p**BigInt(i)));
    const out=[[],[]],omegas=[new Int32Array(13),new Int32Array(13)];let leaves=0;
    function tailTest(t,r){
        if(t<r||t>maxTail)return 0;
        let f=spf[t];if(!f)return 1;
        if(f<r)return 0;
        const b=t/f;
        if(b<f||spf[b])return 0;
        return 2;
    }
    for(let j=primes.length-1;j>=0;j--){
        const r=primes[j],rr=pbig[j],B=U/(rr*rr);
        // The first nine factors have product <=B. Integer power tests are exact.
        function inner(start,left,cap,prod,mod){
            if(left===0){
                leaves++;
                const s=prod*rr,top=Number(U/s),m=(mod*r)%M,v=inv[m];
                if(!v)throw Error('zero inverse');
                for(let side=0;side<2;side++){
                    const t=side?M-v:v;if(t>top)continue;
                    const ct=tailTest(t,r);if(!ct)continue;
                    const q=s*BigInt(t);if(q<L)continue;
                    if(q>U||q%BigInt(M)!==BigInt(side?M-1:1))throw Error('target bounds');
                    out[side].push(q);omegas[side][10+ct]++;
                }
                return;
            }
            for(let i=start;i<=j&&pw[left][i]<=cap;i++)inner(i,left-1,cap/pbig[i],prod*pbig[i],mod*primes[i]%M);
        }
        inner(0,9,B,1n,1);
    }
    const summary=out.map((xs,i)=>{
        xs.sort((a,b)=>a<b?-1:a>b?1:0);
        let minGap=null,pair=null;const buckets={};
        for(let j=0;j<xs.length;j++){
            const q=xs[j];const b=(q/10000000000000000000n).toString();buckets[b]=(buckets[b]||0)+1;
            if(!j)continue;
            const diff=q-xs[j-1];if(diff<=0n)throw Error('duplicate or bad order');
            if(minGap===null||diff<minGap){minGap=diff;pair=[xs[j-1].toString(),q.toString()];}
        }
        return {sign:i?-1:1,count:xs.length,omega11:omegas[i][11],omega12:omegas[i][12],minGap:minGap.toString(),closest:pair,windowPeak:minGap>W?1:'at least 2',first:xs[0].toString(),last:xs.at(-1).toString(),buckets};
    });
    return {upper:U.toString(),lower:L.toString(),maxTail,leaves,summary};
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(reverseAudit()));
