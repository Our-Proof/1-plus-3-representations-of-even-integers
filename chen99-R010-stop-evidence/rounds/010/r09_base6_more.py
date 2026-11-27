"""Exact replay of old+extra5 union+boundary5 for further base-6 masks."""
from pathlib import Path
from math import prod
import json,sys
R=Path(__file__).parent;read=lambda n:json.loads((R/n).read_text())
a=read('r08-boundary-moments40.json');v=read('r08-boundary5.json');old=read('r08-layer30.json');five=read('r08-five-union40.json');lo=read('r08-lower6-sol-more.json')
Q=old['qs'];s=list(map(int,old['single']));pair=old['pair'];scale=old['scale'];gross=int(old['gross'])
U5={q:int(x) for q,x in five['pair']}
rows=[]
for (l,h,n,g,U),(l2,h2,n2,m,u5) in zip(a['groups'],v['upper5']):
    assert (l,h,n)==(l2,h2,n2)
    rows.append((int(g),list(map(int,U)),int(u5)))
A,B=401*10**16,402*10**16
for key in sys.argv[1:] or ['7,11,17']:
    F=set(map(int,key.split(',')));I=[j for j,q in enumerate(Q) if q not in F]
    rb=sum(max(0,g-u5-sum(u[j] for j in I)) for g,u,u5 in rows)
    raw=gross-sum(s[j] for j in I)+sum(int(pair[j][i]) for j in I for i in I if i<j)
    d5=max(0,int(five['single'])-sum(U5[Q[j]] for j in I))
    assert 7 in F # no active 7 star
    upper=(raw-d5-rb+scale-1)//scale+21416854202
    net=int(lo[key])-upper
    D=6*prod(F);ex=[5]+[q for q in Q if q not in F]
    def count(i,m):
        n=B//m-(A-1)//m
        for j in range(i,len(ex)):
            if m*ex[j]>B:break
            n-=count(j+1,m*ex[j])
        return n
    print(key,'D5',d5,'boundary',rb,'upper',upper,'net',net,'true population',count(0,D),flush=True)
