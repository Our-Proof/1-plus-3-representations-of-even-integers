// Count CRT classes with an impossible backward chain of bad complements.
// State is the surviving bad-offset set (not the eliminated set). Counts fit
// exactly in Number because the complete period on N/210 is <2^53.
function chainClasses(L=3757){
    if(L%2!==1||L<3427)throw Error('odd target horizon');
    const A=100000000000000000000n,B=142000000000000000000n,record=101412319996363309069n;
    const qs=[11,13,17,19,23,29,31,37,41,43,47];
    function gcd(a,b){while(b){let r=a%b;a=b;b=r;}return a;}
    function omega(n){let k=0;for(let d=2;d*d<=n;d++)while(n%d===0){n/=d;k++;}return k+(n>1);}
    const ds=[];for(let d=3;d<=L;d+=2)if(gcd(d,210)===1&&omega(d)>=3)ds.push(d);
    const n=ds.length;if(n>22)throw Error('state cap');const size=1<<n,full=size-1;
    if(ds[0]!==1331||ds[1]!==1573||ds[2]!==1859)throw Error('initial bads');
    let dp=new Float64Array(size);dp[full]=1;let period=1;
    for(const q of qs){
        const opts=new Map();
        for(let a=0;a<q;a++){
            let keep=full;
            ds.forEach((d,j)=>{if((210*a-d)%q===0)keep&=~(1<<j);});
            opts.set(keep,(opts.get(keep)||0)+1);
        }
        let nex=new Float64Array(size);
        for(let m=0;m<size;m++)if(dp[m])for(const [keep,c] of opts)nex[m&keep]+=dp[m]*c;
        dp=nex;period*=q;
        if(!Number.isSafeInteger(period)||dp.reduce((a,b)=>a+b,0)!==period)throw Error('CRT count');
    }
    // If consecutive surviving bad positions (including sentinel L+2)
    // have a gap >G, no actual sequence of backwards primes can cross it.
    function impossible(mask,G){
        let last=1;
        for(let j=0;j<n;j++)if(mask&(1<<j)){
            if(ds[j]-last>G)return true;last=ds[j];
        }
        return L+2-last>G;
    }
    let old=0,new1854=0,new1724=0,extra1724=0,with13=0;
    // In the 13-divisible branch d=1573 and every bad multiple of13 removed;
    // count guaranteed four-old-prev-offset event independently below if needed.
    for(let m=0;m<size;m++)if(dp[m]){
        const c=dp[m];if(!(m&3)){old+=c;continue;}
        const a=impossible(m,1854),b=impossible(m,1724);
        if(a&&!b)throw Error('gap monotonicity');
        if(a)new1854+=c;if(b)new1724+=c;if(b&&!a)extra1724+=c;
    }
    const M=BigInt(period),num=B/210n-A/210n,early=(record-1n)/210n-A/210n;
    const cycles=num/M,earlyCycles=early/M;
    // First the disjoint full-period certificate for the long G=1854 class;
    // then extra G=1724-only classes in the early record interval.
    const lower=BigInt(new1854)*cycles,extra=BigInt(extra1724)*earlyCycles;
    return {L,badCount:n,ds,period:String(period),oldClasses:String(old),new1854:String(new1854),new1724:String(new1724),extra1724:String(extra1724),cycles:cycles.toString(),earlyCycles:earlyCycles.toString(),newLower:lower.toString(),extraLower:extra.toString(),combinedLower:(lower+extra).toString()};
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(chainClasses(Number(process.argv[2]||3757))));
