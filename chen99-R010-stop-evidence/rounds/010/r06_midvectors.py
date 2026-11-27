"""Complete middle-conductor operator vectors, independent of W geometry.

Return dyadic plus 15 Abel subdivisions. Dot each complete vector with
(G0,Gminus,Gplus) and select one entire method for the given W stratum.
High and low conductor costs must use the same k0,k1.
"""
from decimal import Decimal as D,localcontext,ROUND_CEILING
from functools import lru_cache
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'008'))
from r06_midconductors import odd_prime_logs,conductor_weight,merged_profile

def middle_vectors(S,E,t,k0,k1,delta,b,a,outer_fn,merged=True,jensen=True):
    with localcontext() as ctx:
        ctx.prec=50
        S,E,t,k0,k1,delta,b,a=map(D,(S,E,t,k0,k1,delta,b,a))
        assert 220<=S<=E<=350 and 0<k0<k1<t<D('.5') and S/3>=72 and b*S>=72
        assert D('.001')<=delta<=D('.015') and (delta<=D('.01') or E<=230)
        assert D('.090')<=a<b<D(1)/3
        ell=D(2).ln(); gamma=(delta+(-b*S).exp()).sqrt(); root=(-S/2).exp()
        def M(v):return conductor_weight(v,merged,jensen)
        @lru_cache(None)
        def outer(v):
            if v<0:return D(0)
            old=D('2.05')*(1+3*v/2+3*v*v/8+v**3/48)
            return old if outer_fn is None else min(old,outer_fn(v))
        C0=Cm=Cp=D(0)
        count=int(((k1-k0)*E/ell).to_integral_value(rounding=ROUND_CEILING))
        for j in range(count):
            low=k0*S+j*ell; high=k0*E+j*ell
            mo=M(high+ell)*outer(t*E-low)
            C0+=mo*(4*(high-S/2).exp()+gamma*(-low).exp())
            Cm+=2*mo
            Cp+=2*gamma*mo
        eps=D('1e-30')
        vectors=[tuple(v*(1+eps)+eps for v in (C0,Cm,Cp))]
        logs=merged_profile(jensen)[0] if merged or jensen else odd_prime_logs
        lo,hi=k0*S,k1*E
        @lru_cache(None)
        def price(start,end):
            cuts=[start]+[v for v in logs if start<v<end]+[end]
            w=M(end)
            A=w*end.exp();B=w;C=w*(-end).exp()
            for x,y in zip(cuts,cuts[1:]):
                m=M(x)
                A+=m*(y.exp()-x.exp()); B+=m*(y-x); C+=m*((-x).exp()-(-y).exp())
            return A,B,C
        for strips in range(1,16):
            C0=Cm=Cp=D(0)
            for j in range(strips):
                x=lo+(hi-lo)*j/strips;y=lo+(hi-lo)*(j+1)/strips
                A,B,C=price(x,y);O=outer(t*E-x)
                C0+=O*(A*root+C*gamma)
                Cm+=O*B
                Cp+=O*B*gamma
            vectors.append(tuple(v*(1+eps)+eps for v in (C0,Cm,Cp)))
        return tuple(vectors)

if __name__=='__main__':
    data=middle_vectors(236,238,'.418','.170','.230','.008','.330','.093',None)
    assert len(data)==16 and all(min(row)>0 for row in data)
    for i,row in enumerate(data):print(i,*row)
