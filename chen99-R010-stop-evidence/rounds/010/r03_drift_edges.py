"""Classify 210 masks by their raw net; exact CRT is then required only at the frontier."""
import r03_drift_star as t
from itertools import combinations
from fractions import Fraction as F
from math import ceil
q,P,base,single,other,grow,root=t.input_model()
upper=t.O+t.D
assert t.w<82*10**12 and t.TH+t.ip+t.ii<82*10**12
nseen=0;rows=[]
def go(j,ids,mask,d,cap,lo):
    global nseen
    first=(t.O//d+1)*d
    if first>upper:return
    nseen+=1
    if lo-(cap+999999)//10**6-22479422533<82*10**12:
        lo=max([lo]+[v for m,v in other if mask&m==m])
        old=lo-(cap+999999)//10**6-22479422533
        if old<82*10**12:
            v=old-t.fee(ids)
            rows.append((v,first,d,tuple(q[i] for i in ids),old,(upper-first)//d+1))
    for k in range(j,len(q)):
        nd=d*q[k]
        if nd>upper:break
        go(k+1,ids+(k,),mask|(1<<k),nd,cap+grow[k]+sum(P[k][l] for l in ids),max(lo,single[k]))
go(0,(),0,210,base,root)
print('D, right, masks, frontier',t.D,upper,nseen,len(rows))
for v,first,d,nom,old,count in sorted(rows):
    print(v,nom,first,count)
    if v<=0:
        assert count==1
        true=tuple(p for p in q if first%p==0)
        if nom!=true:
            print('nominal mask empty; actual',true)
            continue
        delta=first-t.O;y=delta+1;ly=t.logs(y)[0];assert ly>34
        costw=ceil((y+delta*(1+t.logs(F(t.O-2,delta))[1])/ly)/F('42.84'))
        costp=ceil(y/ly); integ=ceil(F(y,100*22**2)+y/t.logs(F(y,100))[0]**2)
        active=[p for p in q if first%p];n=len(active)
        alpha=1-sum(F(1,p-1) for p in active)+sum(F(1,(p-1)*(s-1)) for p,s in combinations(active,2))
        a=alpha+F(n*(n+1),2*840*34);b=alpha+F(n*(n+1),2*840*22)
        cost=max(ceil(a*costw),t.TH+ceil(a*costp+b*integ))
        assert cost<old
        print('actual drift, fee, surplus',delta,cost,old-cost)
