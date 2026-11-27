// Recompute all of the lower bounds that the 4.02e18 certificate uses.
const fs=require('node:fs'),path=require('node:path'),refine=require('./r08_scale_lower.js');
const profile=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
profile.primes=JSON.parse(fs.readFileSync(process.argv[3],'utf8'));
const directory=__dirname;
for(const name of ['r08-lower402.json','r08-pairs402.json']){
    const rows=JSON.parse(fs.readFileSync(path.join(directory,name),'utf8'));
    for(const [key,want] of Object.entries(rows)){
        const skip=[3,5,7,...key.split(',').map(Number).filter(q=>q>0)];
        const got=refine(profile,skip,[40000])[0][1];
        if(got!==want)throw Error(key+' '+got+' '+want);
    }
    console.log(name,Object.keys(rows).length,'exact matches');
}
