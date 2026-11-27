// Recompute all changed-modulus lower bounds from their defining window.
const fs=require('node:fs'),path=require('node:path');
const refine=require('../009/r08_scale_lower.js');
const profile=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
profile.primes=JSON.parse(fs.readFileSync(process.argv[3],'utf8'));
const base=process.argv[4].split(',').map(Number);
for(const table of process.argv.slice(5)){
    const rows=JSON.parse(fs.readFileSync(table,'utf8'));
    for(const [key,want] of Object.entries(rows)){
        const tests=[...base,...key.split(',').map(Number).filter(q=>q)];
        const got=refine(profile,tests,[40000])[0][1];
        if(got!==want)throw Error(table+' '+key+' '+got+' '+want);
    }
    console.log(table,Object.keys(rows).length,'matched lower bounds');
}
