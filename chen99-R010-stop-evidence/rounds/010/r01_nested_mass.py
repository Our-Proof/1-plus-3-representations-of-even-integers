"""Finite true-layer maximum g-mass in each rescaled log-prime label."""
from decimal import Decimal as D,localcontext,ROUND_FLOOR,ROUND_CEILING
from math import isqrt
from functools import lru_cache
from collections import defaultdict
UNIT=1<<58;Q=1<<50

def fl(x):return int(x.to_integral_value(rounding=ROUND_FLOOR))
def ce(x):return int(x.to_integral_value(rounding=ROUND_CEILING))

@lru_cache(None)
def logs(bound=1500000):
    flags=bytearray([1])*(bound+1)
    for p in range(2,isqrt(bound)+1):
        if flags[p]:flags[p*p::p]=bytes((bound-p*p)//p+1)
    result=[]
    # Decimal ln is correctly rounded; 40 digits plus explicit 1e-30
    # outward pads give far more than the Q=2^50 time resolution requires.
    with localcontext() as ctx:
        ctx.prec=40
        for p in range(500001,bound+1,2):
            if flags[p]:result.append((p,D(p).ln(),(UNIT+p-2)//(p-1)))
    return result

def layer(S,E,step,Tlo,Thi):
    assert 500000<=Tlo<Thi<=1500000 and S>0 and E>=S
    with localcontext() as ctx:
        ctx.prec=50
        ratio=E/S;upper=ce(Q*ratio+D('1e-25'));events=defaultdict(list)
        for p,lp,w in logs():
            if not Tlo<p<=Thi:continue
            lowerlog=lp-D('1e-30');upperlog=lp+D('1e-30')
            # Overinclude one neighbouring label on either side. Exact
            # expanded entry/exit tests then remove any impossible events.
            k0=max(1,fl(lowerlog/(ratio*step))-1);k1=ce(upperlog/step)+1
            for k in range(k0,k1+1):
                l=(k-1)*step;h=k*step
                en=lowerlog/h-D('1e-30');ex=upperlog/l+D('1e-30') if l>0 else ratio+1
                if en>ratio+D('1e-30') or ex<1-D('1e-30'):continue
                enter=max(Q,fl(Q*en-D('1e-25')));leave=min(upper,ce(Q*ex+D('1e-25')))
                if enter>leave:continue
                # Entry flag 0 sorts before flag 1 exit at equal time.
                events[k].append((enter,0,w));events[k].append((leave,1,w))
        maxima={}
        for k,ev in events.items():
            cur=best=0
            for _,out,w in sorted(ev):
                if not out:cur+=w;best=max(best,cur)
                else:cur-=w
            assert cur==0 and best>=0
            maxima[k]=best
        return maxima

if __name__=='__main__':
    import json,sys
    from pathlib import Path
    S,E,step=map(D,sys.argv[1:4]);output=sys.argv[4]
    data={f'{lo}_{hi}':layer(S,E,step,lo,hi) for lo,hi in ((500000,750000),(750000,1500000))}
    info={'S':str(S),'E':str(E),'step':str(step),'unit':UNIT,'time_unit':Q,'layers':data}
    target=Path(output);tmp=target.with_suffix(target.suffix+'.tmp');tmp.write_text(json.dumps(info,separators=(',',':'))+'\n');tmp.replace(target)
    print('finite exact mass bins',[(k,len(v)) for k,v in data.items()],flush=True)
