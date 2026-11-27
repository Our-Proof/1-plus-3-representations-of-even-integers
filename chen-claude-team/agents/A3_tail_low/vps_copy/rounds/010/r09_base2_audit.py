"""Independent CRT-allowed quadratic assembly and population for the base-2 family."""
from pathlib import Path
from itertools import combinations
from math import prod
import json
R=Path(__file__).parent
read=lambda n:json.loads((R/n).read_text())
old=read('r08-layer30.json');x=read('r08-both-allowed40.json');L=read('r08-lower2-sol.json')
assert all(old[k]==x[k] for k in ('scale','z','T','rows','gross'))
F={7,11,13,17,19,23,29,31};S=[q for q in x['aux'] if q not in F]
s=dict((q,int(v)) for q,v in x['single']);p={frozenset((q,r)):int(v) for q,r,v in x['pair']}
raw=int(x['rawAllowed'])-sum(s[q] for q in S)+sum(p[frozenset((q,r))] for q,r in combinations(S,2))
cap=(raw+x['scale']-1)//x['scale']+21416854202
key=','.join(map(str,sorted(F)));net=int(L[key])-cap
assert cap==int(x['masks'][key]['upper']) and net==int(x['masks'][key]['net'])
A,B=401*10**16,402*10**16;D=2*prod(F);assert D==13370699342
ex=[3,5]+S
pop=sum((-1)**i*(B//(D*prod(c))-(A-1)//(D*prod(c))) for i in range(len(ex)+1) for c in combinations(ex,i))
print('aux',S,'cap',cap,'net',net,'points',pop)
