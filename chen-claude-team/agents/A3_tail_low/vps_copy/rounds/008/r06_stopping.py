"""Positive rounding certificate for locally stopped signed sieve prefixes."""
from decimal import Decimal as D, getcontext, ROUND_CEILING
from argparse import ArgumentParser
from functools import lru_cache
from r01_jointcost import weights,gm_multiplier

getcontext().prec=50
UNIT=1<<58
T=D(1500000); EPS=D('.000047127'); TINY=D('1e-34')
def up(x):
    return int(x.to_integral_value(rounding=ROUND_CEILING))
@lru_cache(4)
def table(S,S1,a,step,upper,bonf=True,factorial=False,refine_terminal=False):
    loT=T.ln()*S/S1-TINY; z=a*S
    den=2 if upper else 1
    guard=D('1e-5') if S<350 else D('1e-6') if S<380 else D('1e-7')
    scale=(1+guard)/(2*den*a)
    norm=(1+EPS)*z/loT
    original=weights(True,True,bonf,False)
    menus={}
    for is_plus in (False,True):
        lines=sorted(set((cap, ep if is_plus else em, cp if is_plus else cm) for cap,ep,em,cp,cm in original))
        supported=[]
        for cap,err,count in lines:
            if not any(e<=err and n<=count for _,e,n in supported):
                supported.append((cap,err,count))
        menus[is_plus]=supported
    approx={u:[(float(cap),float(err),float(cnt)) for cap,err,cnt in choices] for u,choices in menus.items()}
    # The boundary rule guarantees all retained q*d products have upward tag at most top.
    top=int(D('.58')*S/step)
    def terminal(B,parity):
        hard=min((D('.5')-B*step/S)*v for v in (S,S1))-TINY
        mult=D('.269')/(D('.74')*den)*S1**2*(-hard).exp()
        finite=scale*norm*(1+2/S if upper and not refine_terminal else 1)
        is_plus=upper!=bool(parity)
        # Floats only nominate a legal row. The certified price is recomputed in Decimal.
        f,m,h,ls,rs=map(float,(finite,mult,hard,S,S1))
        menu=menus[is_plus]
        prices=approx[is_plus]
        pick=0
        best=float('inf')
        for i,(cap,err,count) in enumerate(prices):
            if not refine_terminal and cap>h+ls/2+1e-10:break
            excess=cap-h
            gm=max(.016,.269+.5375*excess/(ls if excess>=0 else rs))/.269
            if refine_terminal:gm=min(1.,gm)
            candidate=f*err+m*count*gm
            if candidate<best and (refine_terminal or menu[i][0]<=hard+S/2):
                best=candidate;pick=i
        cap,err,count=menu[pick]
        assert refine_terminal or cap<=hard+S/2
        gm=gm_multiplier(cap-hard,S,S1,True)
        if refine_terminal:gm=min(D(1),gm)
        price=finite*err+mult*count*gm
        return up((price+TINY)*UNIT)
    state=[[terminal(B,parity) for B in range(top+1)] for parity in (0,1)]
    for k in range(int(loT/step)+1,up(z/step)+1):
        l=max(loT,(k-1)*step); h=min(z,k*step)
        if h<=l:continue
        eps=EPS
        for threshold,loc in ((5000000,'.000024261'),(3500000,'.000033310'),(2000000,'.000042861')):
            if l>D(threshold).ln()+TINY:
                eps=D(loc)
                break
        mass=(h/l).ln()+(1+eps).ln()
        if l>=22:
            e=lambda v:D('.12')*v*(-v/2).exp()
            mass=min(mass,((h/l).ln()+e(l)+e(h))/(1-(-l).exp()))
        im=up((mass+TINY)*UNIT)
        fail=up((scale*(1+EPS)*z/l+TINY)*UNIT)
        if factorial:
            # A decision is fixed for every same-bin j-tuple at a given entry state.
            # Relax the elementary symmetric mass to M^j/j! before Horner evaluation.
            child=([0]*(top+1),[0]*(top+1))
            for j in range(top//k,0,-1):
                cur=([0]*(top+1),[0]*(top+1))
                denom=(j+1)*UNIT
                for par in (0,1):
                    checked=par==int(upper)
                    for B in range(j*k,top+1):
                        if checked and B+k>top:
                            cur[par][B]=fail
                        else:
                            extra=0 if B+k>top else (im*child[1-par][B+k]+denom-1)//denom
                            val=state[par][B]+extra
                            cur[par][B]=min(fail,val) if checked else val
                child=cur
            for par in (0,1):
                for B in range(top-k+1):
                    state[par][B]+=(im*child[1-par][B+k]+UNIT-1)//UNIT
            continue
        for B in range(top,-1,-1):
            for par in (0,1):
                nxt=B+k
                checked=(1-par)==int(upper)
                if checked:
                    value=fail if nxt+k>top else min(fail,state[1-par][nxt])
                elif nxt<=top:
                    value=state[1-par][nxt]
                else:
                    # This state cannot be entered for an eligible maximum next prime.
                    continue
                state[par][B]+=(im*value+UNIT-1)//UNIT
    return state[0],guard

def evaluate(S,S1,a,step,cut,upper,bonf,factorial=False,refine_terminal=False):
    assert S>=275 and S1>=S and a>=D('.093') and cut>a and 2*a< D('.58') and step>0
    assert max(up(cut*S/step),up(a*S/step))<=int(D('.58')*S/step)
    W,v=table(S,S1,a,step,upper,bonf,factorial,refine_terminal)
    z=a*S
    if not upper:
        net=(1-2*(-S).exp())*(1-v)/(2*a)-D(W[0])/UNIT
        return net-TINY
    total=D(0)
    for j in range(int(z/step)+1,up(cut*S/step)+1):
        l=max(z,(j-1)*step);h=min(cut*S,j*step)
        if h<=l:continue
        mass=((h/l).ln()+D('.25')*l*(-l/2).exp())/(1-(-l).exp())
        total+=(mass+TINY)*D(W[j])/UNIT
    base=((cut/a).ln()+D('.25')*z*(-z/2).exp())/(1-(-z).exp())
    return total+(1+v)*base/(4*a)+TINY

if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('lo',type=D);parser.add_argument('hi',type=D)
    parser.add_argument('--step',type=D,default=D('.2'));parser.add_argument('--cut',type=D,default=D('.21'))
    parser.add_argument('--a',type=D,default=D('.093'));parser.add_argument('--old-menu',action='store_true')
    parser.add_argument('--factorial',action='store_true')
    parser.add_argument('--refine-terminal',action='store_true')
    args=parser.parse_args()
    values=[evaluate(args.lo,args.hi,args.a,args.step,args.cut,s,not args.old_menu,args.factorial,args.refine_terminal) for s in (False,True)]
    print('lower, upper, difference',*values,values[0]-values[1],flush=True)
