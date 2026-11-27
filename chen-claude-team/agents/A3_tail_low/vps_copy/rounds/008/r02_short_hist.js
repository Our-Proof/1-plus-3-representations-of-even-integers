// Independent CRT marginals and intersections on the only first-prime range used at T=8.
function shortHistogram() {
    const e=[40000],limit=1000000;
    while(e.at(-1)+Math.floor(e.at(-1)/128)<=limit) e.push(e.at(-1)+Math.floor(e.at(-1)/128));
    const composite=new Uint8Array(limit+1), primes=[];
    for(let i=2;i<=limit;i++)if(!composite[i]){
        for(let k=i*i;k<=limit;k+=i)composite[k]=1;
        primes.push(i);
    }
    const aux=primes.filter(q=>q>=17 && q<=89);
    const relevant=primes.filter(a=>a>40000);
    const sum=new Float64Array(e.length);
    for(const q of [1,...aux]) {
        const h=new Int32Array(q),h11=new Int32Array(11*q),h13=new Int32Array(13*q),joint=new Int32Array(143*q);
        let j=0;
        for(let i=0;i<e.length;i++){
            while(j<relevant.length && relevant[j]<=e[i]){
                const a=relevant[j++],u=a%q,s=a%11,t=a%13;
                ++h[u];++h11[11*u+s];++h13[13*u+t];++joint[143*u+13*s+t];
            }
            let v=q===1?Infinity:0;
            for(let u=q===1?0:1;u<q;u++)for(let s=1;s<11;s++)for(let t=1;t<13;t++){
                const survivors=h[u]-h11[11*u+s]-h13[13*u+t]+joint[143*u+13*s+t];
                v=q===1?Math.min(v,survivors):Math.max(v,survivors);
            }
            sum[i]+=q===1?v:-v;
        }
    }
    let previous=0;
    const lo=Array.from(sum,n=>(previous=Math.max(previous,n)));
    return {edges:e,lower:lo};
}
if(typeof require!=='undefined' && require.main===module)console.log(JSON.stringify(shortHistogram()));
