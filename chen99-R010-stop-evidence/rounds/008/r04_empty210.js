// Enclose ranks separately. The dot-product update uses the horizontal
// layers of the growing histogram, independently of any per-row sorting.
function empty210(){
 const B=4010000000000000000n,H=B-1n,z=40000,top=Math.floor(Math.sqrt(Number(H/BigInt(z+1))));
 if(BigInt(top+1)**2n<=H/BigInt(z+1)||BigInt(top)**2n>H/BigInt(z+1))throw Error('integer square root');
 const cexact=top+Math.floor(top/64)+16,sieve=new Uint8Array(cexact+1),P=[];
 for(let p=2;p<=cexact;p++)if(!sieve[p]){
   P.push(p);for(let m=p*p;m<=cexact;m+=p)sieve[m]=1;
 }
 const aux=P.filter(p=>p>7&&p<=89);
 const mod=aux.map((p,i)=>({d:p,phi:p-1,low:true,i}));
 const plen=aux.length;
 for(let i=0;i<plen;i++)for(let j=0;j<i;j++)
   mod.push({d:aux[i]*aux[j],phi:(aux[i]-1)*(aux[j]-1),low:false,i,j});
 function rank(v){let l=0,h=P.length;while(l<h){let m=(l+h)>>1;if(P[m]<=v)l=m+1;else h=m}return l}
 function dus(v){
   const x=BigInt(v),k=x.toString(2).length-1,a=x-(1n<<BigInt(k)),b=x+(1n<<BigInt(k));
   const D=315000000n*b**9n;
   let N=BigInt(k)*693147n*(D/1000000n)-11n*(D/10n);
   for(const j of [1n,3n,5n,7n,9n])N+=2n*(315000000n/j)*a**j*b**(9n-j);
   return Number(x*D/N);
 }
 const edge=[z],upper=[rank(z)],clim=Number(H/BigInt(z+1)**2n);
 while(edge.at(-1)<clim){const u=edge.at(-1),v=Math.min(clim,u+Math.floor(u/64));edge.push(v);upper.push(Math.max(upper.at(-1),v<=cexact?rank(v):dus(v)))}
 const work=[];let gross=0n,total=0n;
 for(let lo=z;BigInt(lo+1)**3n<B;lo+=Math.floor(lo/16)){
   const hi=lo+Math.floor(lo/16),start=rank(lo),last=rank(hi),na=last-start,rows=new Map();
   for(let j=0;j+1<edge.length;j++){
     const [u,v]=[edge[j],edge[j+1]];
     if(v<=lo)continue;
     const t=Math.min(top,v,Number(H/(BigInt(lo+1)*BigInt(Math.max(u,lo)+1))));
     if(t<=lo)break;
     const tpi=rank(t),count=upper[j+1]-(u<lo?start:upper[j]);
     rows.set(tpi,(rows.get(tpi)||0)+count);
   }
   const rs=[...rows].sort((x,y)=>x[0]-y[0]);
   work.push({start,last,na,rs,prof:[]});
 }
 for(const {d,phi,low,i,j} of mod){
   const residues=new Uint16Array(P.length);
   for(let h=0;h<P.length;h++)residues[h]=P[h]%d;
   const units=[];for(let r=0;r<d;r++)if(r%aux[i]!==0&&(low||r%aux[j]!==0))units.push(r);
   if(units.length!==phi)throw Error('unit count');
   for(const g of work){
     const A=new Uint32Array(d),b=new Uint32Array(d);for(let k=g.start;k<g.last;k++)A[residues[k]]++;
     const weights=Uint32Array.from(units,r=>A[r]).sort();if(!low)weights.reverse();
     const population=new Uint32Array(g.rs.at(-1)[0]-g.start+2),out=new Uint32Array(g.rs.length);
     let pos=g.start,dot=0;
     for(let e=0;e<g.rs.length;e++){
       while(pos<g.rs[e][0]){
         const c=++b[residues[pos++]];
         dot+=weights[population[c]++];
       }
       if(!Number.isSafeInteger(dot)||dot>=2**32)throw Error('overflow');
       out[e]=dot;
     }
     g.prof.push(out);
   }
 }
 for(const g of work)for(let k=0;k<g.rs.length;k++){
   const [end,c]=g.rs[k],all=g.na*(end-g.start);
   const ord=aux.map((p,i)=>i).sort((i,j)=>g.prof[j][k]-g.prof[i][k]);
   const chosen=[];let sub=0;
   for(const i of ord){
    let dv=g.prof[i][k];for(const j of chosen){let x=Math.max(i,j),y=Math.min(i,j);dv-=g.prof[plen+x*(x-1)/2+y][k]}
    if(dv>0){sub+=dv;chosen.push(i)}
   }
   gross+=BigInt(c)*BigInt(all);total+=BigInt(c)*BigInt(all-sub);
 }
 return {gross:String(gross),upper:String(total),boxes:work.length,cedges:edge.length,top,cexact};
}
if(typeof require!=='undefined'&&require.main===module)console.log(empty210());
