"""Audit the seven prefix envelopes and sum short-product loss with c summed first."""
from bisect import bisect_right
from decimal import Decimal as Dec, localcontext
from itertools import accumulate
from math import ceil
from pathlib import Path
import json
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'006'))
from r08_powers import triples
from r08_weight import prime_list
A=4*10**18
B=401*10**16
S=10**6
U=7710620915914184+21416841962

def logweight(x,up):
    with localcontext() as c:
        c.prec=60
        k=Dec(x).ln()*S/Dec('42.84')
        return ceil(k.next_plus()) if up else int(k.next_minus())

def small_ratio_bound():
    E=[40000]
    while E[-1]<3_000_000:E.append(min(3_000_000,E[-1]+E[-1]//128))
    ps=prime_list(E[-1]);count=[bisect_right(ps,e) for e in E]
    Adata=json.loads((here/'r02_short_hist.json').read_text())
    e=Adata['edges'];L=Adata['lower']
    assert E[:len(e)]==e and E[len(e)]**3>2*(A-2)//10
    supplied=json.loads((here.parent/'006'/'r08_7x_short_128.json').read_text())
    comparable=list(accumulate((max(0,b-sum(h[i] for h in supplied['counts'].values())) for i,b in enumerate(supplied['base'])),max))
    assert comparable[:len(e)]==L
    cap=logweight(B-((2*(A-2)+9)//10),False)
    H=cap*2*(A-2)
    assert cap<=logweight((32*(B-2)+33)//34,True)
    # Assign actual larger c's to upper endpoints using either lower bound for pi.
    outputs=[]
    for shift in (0,1):
        C=E[:];P=count[:]
        while C[-1]<2*(A-2)//(10*40000**2):
            x=C[-1]+C[-1]//128
            C.append(x)
            with localcontext() as ctx:
                ctx.prec=60
                logtop=ceil((Dec(x).ln()*10**6).next_plus())
                P.append(max(P[-1],x*10**6//(logtop-shift*10**6)))
        moments=[0]+list(accumulate(x*(v-u) for x,u,v in zip(C[1:],P,P[1:])))
        total=0
        for i in range(1,len(e)):
            mult=L[i]-L[i-1]
            if not mult:continue
            for b in range(i+1,len(E)):
                ab=e[i]*E[b]
                if ab*E[b]*10*S>H:break
                n=count[b]-count[b-1]
                last=bisect_right(C,H//(10*S*ab))-1
                diagonal=n*(n+1)//2
                pairs=diagonal+n*(P[last]-P[b])
                endpoint_sum=diagonal*E[b]+n*(moments[last]-moments[b])
                total+=mult*(H*pairs-10*S*ab*endpoint_sum)
        outputs.append((shift,total//(2*(A-2)*S)))
    return cap,outputs

if __name__=='__main__':
    start=logweight((32*(B-2)+33)//34,True)
    weights=[start]+[min(start,logweight(B-j*B//8,True)) for j in range(1,8)]
    prefix=[0]+[min(U,t+(21416841962 if j*B//8>=40000**4 else 0)) for j,t in enumerate(triples[:7],1)]+[U]
    assert weights==sorted(weights,reverse=True) and prefix==sorted(prefix)
    major=(sum(w*(b-a) for w,a,b in zip(weights,prefix,prefix[1:]))+S-1)//S
    cap,bounds=small_ratio_bound()
    print('global weights, upper, short cap:',weights,major,cap)
    for shift,loss in bounds:
        print('log x minus shift, loss, bad cap, net:',shift,loss,major-loss,7269605800772736-major+loss)
