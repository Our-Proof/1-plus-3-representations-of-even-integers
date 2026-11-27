// Rebuild new pair and three-factor-condition lower certificates.
const fs=require('node:fs'),path=require('node:path'),refine=require('../009/r08_scale_lower.js');
const profile=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
profile.primes=JSON.parse(fs.readFileSync(process.argv[3],'utf8'));
for(const name of process.argv.slice(4)){
    let rows=JSON.parse(fs.readFileSync(name,'utf8'));
    for(const [k,w] of Object.entries(rows)){
        const want=Array.isArray(w)?w:[[40000,w]];
        const cutoffs=want.map(x=>x[0]),skip=[3,5,...k.split(',').map(Number).filter(Boolean)];
        const got=refine(profile,skip,cutoffs);
        if(JSON.stringify(got)!==JSON.stringify(want))throw Error(name+' '+k);
    }
    console.log(name,Object.keys(rows).length,'matched');
}
