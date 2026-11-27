"""Transfer a fixed-support 210 certificate beyond its original upper end."""
from itertools import combinations
from functools import lru_cache
from math import prod
A,B=4*10**18,401*10**16
N0=B//210*210
QS=(11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89)
L=469793440547

def new_masks(end):
    points=set()
    def visit(i,d):
        if d>end: return
        if B//d==(A-1)//d:
            # Every superset multiple is already a multiple of d.
            for n in range((B//d+1)*d,end+1,d):
                points.add(n)
            return
        for j in range(i,len(QS)):
            visit(j+1,d*QS[j])
    visit(0,210)
    return sorted(points)

if __name__=='__main__':
    right=N0+210*((L-1)//48)
    points=new_masks(right)
    print('base, right, next, sparse targets',N0,right,right+210,len(points))
    print(points[:8],points[-3:])

def drift(delta):
    """Upper unweighted tail or weighted logarithm translation, whichever is larger."""
    from decimal import Decimal as D,localcontext,ROUND_CEILING
    with localcontext() as ctx:
        ctx.prec=60
        d,x=D(delta),D(N0-2)
        logd,logx,log2d,log2=d.ln(),x.ln(),(2*d).ln(),D(2).ln()
        c=D('1.1')
        main=d*logd/(logd-c)-d*log2/(logd-1)+d.sqrt()
        main+=4*d*log2/logd
        main+=d*x/((x-d)*(logx-c))
        main+=d*(( (logx-c)/(log2d-c) ).ln()+log2/(log2d-c))
        # Six elementary constants are rounded to 60 significant digits.
        # One full witness above the rounded value covers those operations.
        return int(max(main/D('42.84'),(d+1)/((d+1).ln()-c)).to_integral_value(rounding=ROUND_CEILING))+1

def right_from_log():
    lo,hi=10**12//210,10**15//210
    while hi-lo>1:
        k=(lo+hi)//2
        if drift(210*k)<L:lo=k
        else:hi=k
    return N0+210*lo,drift(210*lo),drift(210*hi)
