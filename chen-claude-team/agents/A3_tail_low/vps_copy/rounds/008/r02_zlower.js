// Recompute all ascending cutoffs in a single pass for each small-prime mask.
const fs = require('node:fs');
const path = require('node:path');
const child = require('node:child_process');
const base=path.join(__dirname,'../006');
const refine=Function(fs.readFileSync(path.join(base,'r05_refine.js'),'utf8')+'; return refine;')();
const z=[1300,1600,2000,2500,3000,4000,5000,7000,10000,15000,20000];
const profile=JSON.parse(child.execFileSync('python3',[path.join(base,'r05_refine.py'),'25','20000','31']));
const q=[3,5,7,11,13],masks={};
for(let d=1; d<=15015;d++) if(15015%d===0) {
    masks[d]=refine(profile,q.filter(p=>d%p===0),z,d%3?3:1).map(r=>r[1]);
}
console.log(JSON.stringify({z,masks}));
