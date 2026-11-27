"""Verify the two-prime decompositions of all 257 evens at the public run's upper edge."""
import json
from math import isqrt
from pathlib import Path
from sys import path

here = Path(__file__).resolve().parent
path.insert(0, str(here.parent / '001'))
from r08_verify import certify_primes, require

data = json.loads((here/'r09_external_sample.json').read_text())
end = 4_003_000_000_000_000_000
require((data['first'],data['last']) == (end-512,end), 'wrong interval')
proved = certify_primes(data['lucas'])
anchors = data['anchors']
require(all(q in proved for q in anchors), 'unproved anchor')
def trial(p):
    return p >= 2 and all(p%d for d in range(2,isqrt(p)+1))
for n in range(end-512,end+1,2):
    require(any(trial(n-q) for q in anchors), f'uncovered even: {n}')
require(end-17 in anchors and trial(17), 'missing endpoint decomposition')
print(f'{(end-data["first"])//2+1} evens, {len(anchors)} anchors, {len(proved)} prime nodes')
print(f'{end} = 17 + {end-17}')
