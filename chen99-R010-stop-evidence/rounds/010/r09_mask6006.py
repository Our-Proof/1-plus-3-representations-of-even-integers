"""Independent assembly of extra forbidden modulus 5 in base-6 family."""
from pathlib import Path
import json
R=Path(__file__).parent
read=lambda n:json.loads((R/n).read_text())
old=read('r08-layer30.json');five=read('r08-five-union40.json');lo=read('r08-lower6-sol.json')
assert all(old[k]==five[k] for k in ('z','T','rows','gross','qs','scale'))
Q=old['qs'];gross=int(old['gross']);S=list(map(int,old['single']));pair=old['pair'];scale=old['scale'];F={7,11,13}
G=[i for i,q in enumerate(Q) if q not in F]
U5={q:int(v) for q,v in five['pair']};D5=max(0,int(five['single'])-sum(U5[Q[i]] for i in G))
cap=gross-sum(S[i] for i in G)+sum(int(pair[j][i]) for j in G for i in G if i<j)-D5
new=(cap+scale-1)//scale+21416854202
net=int(lo['7,11,13'])-new
row=five['masks']['7,11,13'];assert int(row['refund'])==D5 and int(row['cap'])==new and int(row['net'])==net and row['star']=='0'
A,B=401*10**16,402*10**16
D=6006;ex=[5]+[q for q in Q if q not in F]
def count(i,m):
    n=B//m-(A-1)//m
    for j in range(i,len(ex)):
        if m*ex[j]>B:break
        n-=count(j+1,m*ex[j])
    return n
pts=count(0,D)
print('extra5 refund',D5,'total bad cap',new,'net',net,'true exact population',pts)
