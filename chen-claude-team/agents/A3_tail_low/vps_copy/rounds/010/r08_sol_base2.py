"""Verify the base-2 family with neither 3 nor 5 dividing the target."""
from pathlib import Path
from itertools import combinations
from math import prod
import json
R=Path(__file__).resolve().parent
d=json.loads((R/'r08-both-allowed40.json').read_text());L=json.loads((R/'r08-lower2-sol.json').read_text());more=json.loads((R/'r08-lower2-sol-13370699342.json').read_text())
forced=(7,11,13,17,19,23,29,31);test=(37,41,43,47,53);step=2*prod(forced);assert step==13370699342
S={q:int(v) for q,v in d['single']};P={frozenset((q,r)):int(v) for q,r,v in d['pair']};g=int(d['rawAllowed']);four=21_416_854_202
cap=(g-sum(S[q] for q in test)+sum(P[frozenset(t)] for t in combinations(test,2))+999999)//10**6+four
l=int(L[','.join(map(str,forced))]);assert l-cap==187983934425639
cap2=(g+999999)//10**6+four
m=min(int(v)-cap2 for k,v in more.items());assert m==101887371914396
assert {next(iter(set(map(int,k.split(',')))-set(forced))) for k in more}==set(test)
A,B=401*10**16,402*10**16
cnt=lambda excluded:sum((-1)**k*(B//(step*prod(q))-(A-1)//(step*prod(q))) for k in range(len(excluded)+1) for q in combinations(excluded,k))
print(step,cnt((3,5)+test),cnt((3,5)),min(l-cap,m));assert cnt((3,5)+test)==355133 and cnt((3,5))==398883
