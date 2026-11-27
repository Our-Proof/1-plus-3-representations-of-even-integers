// Recreate the directed-rounding table. Requires Node.js and Python 3.
const path=require('node:path'), fs=require('node:fs');
const {execFileSync}=require('node:child_process');
const folder=path.resolve(__dirname,'../006');
const src=fs.readFileSync(path.join(folder,'r05_refine.js'),'utf8');
const refine=Function(src+';return refine')();
const profile=JSON.parse(execFileSync('python3',[path.join(folder,'r05_refine.py'),'25','3000','31']));
const q=[3,5,7,11,13], lower={};
for(let d=1; d<=15015; ++d) if(15015%d===0) {
    const skip=q.filter(p=>d%p===0);
    lower[d]=refine(profile,skip,[3000],d%3?3:1)[0][1];
}
console.log(JSON.stringify(lower));
