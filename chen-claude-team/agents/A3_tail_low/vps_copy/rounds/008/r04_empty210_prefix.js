// All seven cuts share one sweep for the true smallest-prime residue histograms.
function prefix210(){
  const B=4010000000000000000n,z=40000,Z=40000n,mask=new Uint8Array(2000001),P=[];
  for(let n=2;n<mask.length;n++)if(!mask[n]){P.push(n);for(let m=n*n;m<mask.length;m+=n)mask[m]=1}
  const aux=P.filter(p=>p>7&&p<=89);
  function pi(v){let l=0,h=P.length;while(l<h){let m=l+h>>1;if(P[m]<=v)l=m+1;else h=m}return l}
  function dus(v){if(v<=2000000)return pi(v);let x=BigInt(v),k=x.toString(2).length-1,aa=x-(1n<<BigInt(k)),bb=x+(1n<<BigInt(k)),base=315000000n*bb**9n,num=(BigInt(k)*693147n*315n-346500000n)*bb**9n;for(const m of [1n,3n,5n,7n,9n])num+=2n*(315000000n/m)*aa**m*bb**(9n-m);return Number(x*base/num)}
  const all=new Map(),scale=1000000n;
  for(let cut=1;cut<=7;cut++){
    const V=B*BigInt(cut)/8n+1n;
    let c=Math.round(Math.cbrt(Number(V)));while(BigInt(c)**3n>=V)c--;while(BigInt(c+1)**3n<V)c++;
    let u=1n,v=1n,last=pi(z);const edges=[],rem=[],mass=[];
    while(Z**3n*u<V*v){
      rem.push(Math.min(c,Number((V*v-1n)/(Z*Z*u))));
      u*=257n;v*=256n;const t=Math.min(Number((Z*u-1n)/v),Number((V-1n)/(Z*Z)));
      edges.push(Math.min(c,t));const rank=Math.max(last,dus(t));mass.push(BigInt(rank-last));last=rank;
    }
    for(let j=0;2*j<mass.length;j++){if(!mass[j])continue;
      for(let k=j;k+j<mass.length;k++){if(!mass[k])continue;
        const t=Math.min(edges[j],rem[j+k]);if(t<=z)continue;
        let cells=all.get(t);if(!cells){cells=Array(7).fill(0n);all.set(t,cells)}
        cells[cut-1]+=j==k?mass[j]*(mass[j]+1n)/2n:mass[j]*mass[k];
      }
    }
  }
  const rows=[...all].sort((a,b)=>a[0]-b[0]),start=pi(z);
  function hist(d,low){
    const freq=new Uint32Array(d),out=new Uint32Array(rows.length);
    let pos=start,hi=0,lo=0,missing=d-1;
    const h=new Uint32Array(P.length+1);h[0]=missing;
    for(let i=0;i<rows.length;i++){
      while(pos<P.length&&P[pos]<=rows[i][0]){
        const idx=P[pos++]%d,old=freq[idx]++;
        if(low){h[old]--;h[old+1]++;if(!h[lo])lo++}else if(old==hi)hi++;
      }
      out[i]=low?lo:hi;
    }
    return out;
  }
  const one=aux.map(s=>hist(s,true)),two=aux.map(()=>[]);
  for(let i=0;i<aux.length;i++)for(let j=0;j<i;j++)two[i][j]=two[j][i]=hist(aux[i]*aux[j],false);
  let total=Array(7).fill(0n);
  for(let k=0;k<rows.length;k++){
    const order=aux.map((p,i)=>i).sort((i,j)=>one[j][k]-one[i][k]);let drop=0,selected=[];
    for(let i of order){let v=one[i][k];for(let j of selected)v-=two[i][j][k];if(v>0){drop+=v;selected.push(i)}}
    const count=BigInt(pi(rows[k][0])-start-drop);
    for(let i=0;i<7;i++)total[i]+=count*rows[k][1][i];
  }
  return total.map(String);
}
if(typeof require!=='undefined'&&require.main===module)console.log(prefix210());
