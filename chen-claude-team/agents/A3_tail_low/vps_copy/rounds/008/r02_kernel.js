// Ordinary-mask test of T at the same two cutoffs after taper reflection.
const qs=[1,3], zs=[5000,7000];
function kernelScan(refine,table,primes) {
    const result=[];
    for(const [label,entry] of Object.entries(table)) {
        const prof={...entry.coeff,primes};
        for(const d of qs) {
            const rows=refine(prof,d===3?[3]:[],zs,d===3?1:3);
            for(const [z,v] of rows)result.push([Number(label),entry.Y,d,z,v]);
        }
    }
    return result;
}
if(typeof module!=='undefined' && require.main===module) {
    const fs=require('node:fs'),path=require('node:path'),child=require('node:child_process');
    const dir=path.join(__dirname,'../006');
    const refine=Function(fs.readFileSync(path.join(dir,'r05_refine.js'),'utf8')+';return refine;')();
    const table=JSON.parse(child.execFileSync('python3',[path.join(__dirname,'r02_kernel.py')]));
    const ps=JSON.parse(child.execFileSync('python3',[path.join(dir,'r05_refine.py'),'25','7000','31'])).primes;
    console.log(JSON.stringify(kernelScan(refine,table,ps)));
}
