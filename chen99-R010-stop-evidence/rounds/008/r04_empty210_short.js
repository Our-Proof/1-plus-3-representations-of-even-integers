function partial210() {
 const Z=40000,A=4000000000000000000n,B=4010000000000000000n,S=1000000n,Q=4284n;
 const V=new Uint8Array(3000001),primes=[];
 for(let i=2;i<V.length;i++)if(!V[i]){primes.push(i);for(let j=i*i;j<V.length;j+=i)V[j]=1;}
 function rank(x){let l=0,h=primes.length;while(l<h){let m=(l+h)>>1;if(primes[m]<=x)l=m+1;else h=m;}return l}
 function logParts(x,low){x=BigInt(x);const k=BigInt(x.toString(2).length-1),a=x-(1n<<k),b=x+(1n<<k),D=3465000000n*b**9n*(b*b-a*a);let num=k*(low?693147n:693148n)*(D/1000000n);for(let j of [1n,3n,5n,7n,9n])num+=2n*(3465000000n/j)*a**j*b**(9n-j)*(b*b-a*a);if(!low)num+=2n*315000000n*a**11n;return [num,D];}
 const edges=[Z];while(edges.at(-1)<3000000)edges.push(Math.min(3000000,edges.at(-1)+Math.floor(edges.at(-1)/128)));
 const aux=primes.filter(x=>x>13&&x<=89),qs=[1,...aux],L=Array(edges.length).fill(0);
 for(const q of qs){
   const df=new Uint32Array(q),ag=new Uint32Array(q*11),bg=new Uint32Array(q*13),crt=new Uint32Array(q*143);
   let pos=rank(Z);
   for(let i=0;i<edges.length;i++){
     while(pos<primes.length&&primes[pos]<=edges[i]){
        const p=primes[pos++],r=p%q;df[r]++;ag[11*r+p%11]++;bg[13*r+p%13]++;crt[r*143+(p%11)*13+p%13]++;
     }
     let ext=q==1?1e20:0;
     for(let r=q==1?0:1;r<q;r++)for(let u=1;u<11;u++)for(let v=1;v<13;v++){
       const s=df[r]-ag[r*11+u]-bg[r*13+v]+crt[r*143+u*13+v];ext=q===1?Math.min(ext,s):Math.max(ext,s);
     }
     L[i]+=q===1?ext:-ext;
   }
 }
 for(let i=1;i<L.length;i++)L[i]=Math.max(L[i],L[i-1],0);
 const capX=B-(2n*(A-2n)+9n)/10n;
 const [lc,dc]=logParts(capX,true);let cap=(lc*100n*S)/(dc*Q);
 const bcount=edges.map(rank),ce=edges.slice(),cx=bcount.slice();while(ce.at(-1)<Number(2n*(A-2n)/(10n*BigInt(Z)**2n))){
  const x=ce.at(-1)+Math.floor(ce.at(-1)/128);ce.push(x);const [lu,du]=logParts(x,false);cx.push(Math.max(cx.at(-1),Number(BigInt(x)*du/(lu-du))));
 }
 // First-factor cumulative distribution with equal-rank atoms charged at the right endpoint.
 const A1=[0n];for(let i=1;i<L.length;i++)A1[i]=A1[i-1]+BigInt(L[i]-L[i-1])*BigInt(edges[i]);
 let num=0n;
 for(let b=1;b<edges.length;b++){let last=b-1;for(let c=b;c<ce.length;c++){
    const rate=10n*S*BigInt(edges[b])*BigInt(ce[c]),high=cap*2n*(A-2n);
    while(last>=0&&BigInt(edges[last])*rate>high)last--;
    if(last<0)break;
    const bn=BigInt(bcount[b]-bcount[b-1]),cn=BigInt(cx[c]-cx[c-1]),count=b===c?bn*(bn+1n)/2n:bn*cn;
    num+=count*(high*BigInt(L[last])-rate*A1[last]);
 }}
 const short=num/(2n*(A-2n)*S);
 return {short:String(short),cap:String(cap),lastCount:L.at(-1)};
}
if(typeof require!=='undefined'&&require.main===module)console.log(partial210());
