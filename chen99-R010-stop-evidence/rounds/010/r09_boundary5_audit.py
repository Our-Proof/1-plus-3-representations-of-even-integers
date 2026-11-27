"""Odd-only prime support independently checks mod-5 maxima and joint refund."""
from pathlib import Path
from math import isqrt
import json
R=Path(__file__).parent
read=lambda n:json.loads((R/n).read_text())
a=read('r08-boundary-moments40.json');v=read('r08-boundary5.json');old=read('r08-layer30.json');five=read('r08-five-union40.json');lo=read('r08-lower6-sol.json')
assert all(a[k]==v[k] for k in ('scale','raw','bad'))
assert len(a['groups'])==len(v['upper5'])
M=max(h for l,h,n,g,u in a['groups']);N=(M+1)//2
odd=bytearray(b'\1')*N;odd[0]=0
for p in range(3,isqrt(M)+1,2):
    if odd[p//2]:
        j=p*p//2;odd[j::p]=bytes((N-1-j)//p+1)
rows=[]
for (l,h,n,g,U),(l2,h2,n2,m,u5) in zip(a['groups'],v['upper5']):
    assert (l,h,n)==(l2,h2,n2)
    c=[0]*5
    for x in range(l+1+(l%2),h+1,2):
        assert x%2
        if odd[x//2]:c[x%5]+=1
    assert c[0]==0 and sum(c)==n and max(c)==m
    u5=(int(g)*m+n-1)//n;assert u5==int(v['upper5'][len(rows)][4])
    rows.append((int(g),list(map(int,U)),u5))
Q=a['qs'];F={7,11,13};I=[j for j,q in enumerate(Q) if q not in F]
rb=sum(max(0,g-u5-sum(u[j] for j in I)) for g,u,u5 in rows)
s=list(map(int,old['single']));pair=old['pair'];scale=old['scale'];gross=int(old['gross'])
raw=gross-sum(s[j] for j in I)+sum(int(pair[j][i]) for j in I for i in I if i<j)
D5=int(five['masks']['7,11,13']['refund']);upper=(raw-D5-rb+scale-1)//scale+21416854202
net=int(lo['7,11,13'])-upper
print('validated fine a bins',len(rows),'largest a',M,'extra-boundary refund',rb,'combined upper',upper,'net',net)
