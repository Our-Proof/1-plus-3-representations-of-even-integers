"""Prototype coefficient-one upper stop tree for switched sieve dimension one.
The output is only the finite model upper main factor; bilinear and terminal
costs are separate. All selected medium rows are coefficient-one true rights.
"""
from decimal import Decimal as D,getcontext
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'008'))
from r06_stopping import T,EPS,UNIT,TINY,weights,up

def upper(S,E,b,t,step,snapshot=None):
    S,E,b,t,step=map(D,(S,E,b,t,step));getcontext().prec=50
    assert 200<=S<=E<=350 and D('.3')<=b<t<D('.5')
    T0,eps0=T,EPS
    data=None
    if snapshot is not None:
        import json
        row=json.loads(Path(snapshot).read_text())
        assert not row.get('small-selberg',False)
        T0,eps0=D(row['T']),D(row['eps'])
        data=[tuple(map(D,v)) for v in row['medium_weights']]
    floor=T0.ln()*S/E-TINY; z=b*S
    top=int(t*S/step)
    assert up(z/step)<=top and z>floor>10
    if data is None:data=weights(True,True,True,False)
    menus=[]
    for direction in (False,True):
        lines=sorted(set((cap,ep if direction else em) for cap,ep,em,_,_ in data))
        keep=[]; best=D('Infinity')
        for cap,err in lines:
            if err<best:keep.append((cap,err));best=err
        assert keep and keep[0][0]==0
        menus.append(keep)
    state=[[],[]];norm=(1+eps0)*z/floor
    for B in range(top+1):
        gap=max(D(0),t*S-B*step-TINY)
        for e in (0,1):
            choices=(err for cap,err in menus[not bool(e)] if cap<=gap)
            state[e].append(up((norm*min(choices)+TINY)*UNIT))
    for k in range(int(floor/step)+1,up(z/step)+1):
        lo,hi=max(floor,(k-1)*step),min(z,k*step)
        if hi<=lo:continue
        eps=eps0
        for p,h in ((5000000,'.000024261'),(3500000,'.000033310'),(2000000,'.000042861')):
            if lo>D(p).ln()+TINY:eps=D(h);break
        mass=(hi/lo).ln()+(1+eps).ln()
        if lo>=22:
            err=lambda x:D('.12')*x*(-x/2).exp()
            mass=min(mass,((hi/lo).ln()+err(lo)+err(hi))/(1-(-lo).exp()))
        im=up((mass+TINY)*UNIT)
        fail=up(((1+eps0)*z/lo+TINY)*UNIT)
        out=[row[:] for row in state]
        for initial in (0,1):
            for B in range(top+1):
                nmax=(top-B)//k+1;more=0
                for n in range(nmax,0,-1):
                    end=B+n*k;e=initial^(n%2);tested=e==1
                    if end>top:
                        more=fail if tested else 0;continue
                    den=UNIT*(n+1)
                    proceed=state[e][end]+(im*more+den-1)//den
                    if tested:more=fail if end+k>top else min(fail,proceed)
                    else:more=proceed
                out[initial][B]+=(im*more+UNIT-1)//UNIT
        state=out
    return D(1)+D(state[0][0])/UNIT+D('1e-25')

if __name__=='__main__':
    for t in map(D,('.45','.46','.47')):
        f=upper(222,223,'.3332',t,'.20')
        print(t,'F finite<',f,'switch coefficient<',f/(2*D('.3332')),flush=True)
