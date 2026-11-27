"""Direct rational verification of every unordered pair of small Chen summands."""
from fractions import Fraction
from math import isqrt
from r05_dyadic import decimals
from r05_rv import lower

def factors(value):
    out=[]
    d=2
    while d*d<=value:
        while value%d==0:
            value//=d
            out.append(d)
        d+=1
    if value>1:out.append(value)
    return out

def certificate(limit):
    anchors=[a for a in range(3,limit+1,2) if len(factors(a)) in (1,2)]
    t=Fraction(0)
    for j,b in enumerate(anchors):
        for a in anchors[:j]:
            f=Fraction(1)
            for r in set(factors(b-a))-{2}:
                f*=Fraction(r-1,r-2)
            t+=f
    v=lower(len(anchors),t,limit)
    print('bound',limit,'anchors',len(anchors),'pairs',len(anchors)*(len(anchors)-1)//2,'exact T',t,'dyadic proportion >',decimals(v),flush=True)
    assert v>Fraction(2,15)
if __name__=='__main__':
    for u in (200,400):certificate(u)
