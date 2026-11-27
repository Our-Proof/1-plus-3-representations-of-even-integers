"""Replay four translated exceptions via two half-mask tables and surviving events."""
from pathlib import Path
from math import prod
from runpy import run_path
import json
from r09_move_check import I

HERE=Path(__file__).resolve().parent
B=402*10**16
N0=B//210*210
D=2499999999999810
END=N0+D

def read(name):return json.loads((HERE/name).read_text())
def half_data(qs,indices,single,intersections,lowers):
    out=[]
    for mask in range(1<<len(indices)):
        gone={i for b,i in enumerate(indices) if mask>>b&1}
        active=set(indices)-gone
        divisor=prod(qs[i] for i in gone)
        local=-sum(single[i] for i in active)+sum(v for (i,j),v in intersections.items() if i in active and j in active)
        names={qs[i] for i in gone}
        lower=max(v for f,v in lowers if f<=names)
        out.append((divisor,active,local,lower,gone))
    return out

def drift(radius=D):
    d,x=I(radius),I(N0-2)
    l,y,h,w=d.log(),x.log(),I(2).log(),(2*d).log()
    c=I('1.1')
    # The caller charges the next integer strictly above sqrt(D).
    root=I(int(d.sqrt().a)+1)
    weighted=(d*l/(l-c)+root+4*d*h/l+d*x/((x-d)*(y-c))+
              d*((((y-c)/(w-c)).log())+h/(w-c)))/42
    counts=(d+1)/((d+1).log()-c)
    return weighted.ceil(),counts.ceil()
def main():
    data=read('r08-layer402.json')
    qs=data['qs']
    assert data['scale']==10**6 and data['T']==8 and data['z']==40000
    s=list(map(int,data['single']))
    arr=data['pair']
    mat={(i,j):int(v) for i,row in enumerate(arr) for j,v in enumerate(row) if v}
    assert all(i>j for i,j in mat)
    gross=int(data['gross'])
    assert gross-sum(s)+sum(mat.values())==int(data['empty'])
    singles=read('r08-lower402.json')
    pairs=read('r08-pairs402.json')
    lo=[(set(),int(singles.pop('0')))]
    lo.extend(({int(q)},int(v)) for q,v in singles.items())
    lo.extend((set(map(int,p.split(','))),int(v)) for p,v in pairs.items())
    # All saved two-prime lower bounds are contained in the left half.
    assert all(f<=set(qs[:10]) for f,_ in lo if len(f)==2)
    left=half_data(qs,range(10),s,mat,lo)
    right=sorted(half_data(qs,range(10,20),s,mat,lo),key=lambda row:row[0])
    fees=drift()
    cost=max(fees)
    print('base, first, last, count',N0,N0+210,END,D//210)
    print('weighted, unit, uniform fee',*fees,cost)
    exceptional={}
    least=None
    count=0
    for gl,al,ul,ll,fl in left:
        cross={i:sum(mat.get((i,j),0) for j in al) for i in range(10,20)}
        for gr,ar,ur,lr,fr in right:
            m=210*gl*gr
            if m>END:break
            first=(N0//m+1)*m
            if first>END:continue
            count+=1
            cap_micro=gross+ul+ur+sum(cross[i] for i in ar)
            net=max(ll,lr)-(cap_micro+999999)//10**6-21416854202-cost
            group=tuple(qs[i] for i in sorted(fl|fr))
            if net>0:
                if least is None or net<least[0]:
                    least=(net,group)
            else:
                for n in range(first,END+1,m):
                    exceptional.setdefault(n,[]).append((group,net))
    patch=read('lead_402_sparse.json')
    pairs=dict(patch['pairs'])
    assert len(pairs)==len(patch['pairs']) and pairs.keys()==exceptional.keys() and patch['span']==D
    roots=[v for n,p in pairs.items() for v in (p,n-p)]
    run_path(str(HERE.parent/'001/r09_verify.py'))['verify_prime_table'](patch['lucas'],roots)
    for n,values in sorted(exceptional.items()):
        actual=tuple(q for q in qs if n%q==0)
        selected={i for i,q in enumerate(qs) if n%q}
        actual_cap=gross-sum(s[i] for i in selected)+sum(v for (i,j),v in mat.items() if i in selected and j in selected)
        actual_lower=max(v for subset,v in lo if subset<=set(actual))
        margin=actual_lower-(actual_cap+999999)//10**6-21416854202
        local=max(drift(n-N0))
        assert margin>local
        print('patch',n,pairs[n],n-pairs[n],'actual mask',actual,'raw',values,'actual margin',margin,'local fee',local,'slack',margin-local)
    print('feasible masks',count,'least positive margin',least,'lucas nodes',len(patch['lucas']))
if __name__=='__main__':main()
