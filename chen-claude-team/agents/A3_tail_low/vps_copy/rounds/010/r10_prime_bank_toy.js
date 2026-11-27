// Independently replay the bank/tree and dyadic-folding structure on a tiny
// prime interval.  This does not repeat the 160-million production sieve.
const fs=require('fs'), vm=require('vm'), path=require('path');
const orig=fs.readFileSync(path.join(__dirname,'lead_prime_bank.js'),'utf8');
const code=orig.replace('const bottom=3000000, top=160000000','const bottom=1000, top=20000')
    .replace('const top=160000000, bottom=10000000','const top=20000, bottom=1000')
    .replace('const power=22, mask=','const power=8, mask=')
    .replace('i>=17;--i','i>=4;--i');
if (code===orig) throw new Error('toy source substitutions failed');
const ctx={};vm.createContext(ctx);vm.runInContext(code,ctx);
function prime(n) {
    if(n<2)return false;
    for(let p=2;p*p<=n;p++)if(n%p===0)return false;
    return true;
}
function check(q,msg){if(!q)throw new Error(msg);}
const bottom=1000,top=20000,ps=[];
const marked=ctx.primeSieve(top);
for(let n=3;n<=top;n+=2)check(!marked(n)===prime(n),'odd sieve '+n);
for(let n=bottom+1;n<top;n+=2)if(prime(n))ps.push(n);

function bruteBank(F,base,z,two) {
    const wheel=[];for(let p=3;p<=z;p+=2)if(prime(p)&&p!==base)wheel.push(p);
    let min=Infinity,classes=0,minBank=Infinity;
    for(let a=two?0:1;a<F;a++){
        if(!two&&a%base===0)continue;
        const keys=two?[(a+F-1)%F,(a+1)%F].filter(x=>x%base):[a];
        const live=ps.filter(p=>keys.includes(p%F));
        minBank=Math.min(minBank,live.length);classes++;
        function visit(xs,j){
            if(j===wheel.length){min=Math.min(min,xs.length);return;}
            const p=wheel[j];
            for(let c=1;c<p;c++)visit(xs.filter(n=>n%p!==c),j+1);
        }
        visit(live,0);
    }
    const got=ctx.checkBank(two?0:1,F,z,min,wheel.length,F,base,two);
    check(!('inconclusive' in got),'toy tree failed');
    check(got.classes===classes&&got.smallestBank===minBank&&got.survivors>=min,'toy tree count');
    return {F,classes,minimum:min,treeLower:got.survivors};
}

const banks=[bruteBank(81,3,13,false),bruteBank(101,101,7,true)];
const hist=ctx.dyadicBank();check(hist.total===ps.length,'toy histogram population');
for(const row of hist.rows){
    const F=2**row.i;let worst=[Infinity,Infinity,Infinity];
    for(let a=0;a<F;a+=2){
        const keys=[(a+F-1)%F,(a+1)%F];
        const candidates=ps.filter(p=>keys.includes(p%F));
        worst[0]=Math.min(worst[0],candidates.length);
        for(let r=1;r<3;r++) {
            const x=candidates.filter(p=>p%3!==r);
            worst[1]=Math.min(worst[1],x.length);
            for(let s=1;s<5;s++)worst[2]=Math.min(worst[2],x.filter(p=>p%5!==s).length);
        }
    }
    check(JSON.stringify(worst)===JSON.stringify(row.worst),'toy folded histogram '+row.i);
}
console.log(JSON.stringify({primeCount:ps.length,banks,dyadic:hist.rows}));
