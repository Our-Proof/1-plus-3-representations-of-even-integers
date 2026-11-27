"""Construct and verify the unique sparse point in the 4.06e18 window."""
from pathlib import Path
import json,sys
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'009'))
from lead_402_patch import build,certify_primes

n=4054527094019783850
target=Path(__file__).with_name('r08-patch406.json')
if '--build' in sys.argv:
    target.write_text(json.dumps(build([n]),separators=(',',':'))+'\n')
rows=json.loads(target.read_text())
assert len(rows['pairs'])==1 and rows['pairs'][0][0]==n
p=rows['pairs'][0][1]
primes=certify_primes(rows['lucas'])
assert p in primes and n-p in primes
print(n,p,n-p,len(primes))
