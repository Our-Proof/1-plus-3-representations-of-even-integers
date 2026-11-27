// Recompute two lower sieves from the defining 4.02e18 window profile.
const fs = require('node:fs');
const refine = require('../009/r08_scale_lower.js');
const profile = JSON.parse(fs.readFileSync(process.argv[2], 'utf8'));
profile.primes = JSON.parse(fs.readFileSync(process.argv[3], 'utf8'));
if (profile.end !== '4020000000000000000' || profile.T !== 8 ||
    profile.z !== 40000 || profile.denominator !== 4284) throw Error('window');
const result = {};
for (const p of [31, 37]) {
    result['11,'+p] = refine(profile,[3,5,11,p],[40000])[0][1];
}
process.stdout.write(JSON.stringify(result)+'\n');
