"""Multiple-prime exact-mask middle-conductor spacing, all terms together.
Each selected small-prime set is partitioned into its actual binary masks.
For group G with product g|r, Farey spacing is >=g/R^2. The complementary
modulus is coprime to g; either a joint exclusion bound or the minimum of
available single-prime exclusion bounds is valid independently.
"""
from decimal import Decimal as D,localcontext,ROUND_CEILING
from functools import lru_cache
from itertools import combinations
from math import prod
from bisect import bisect_right
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'008'))
from r06_midconductors import odd_primes
P=(3,5,7,11,13);GRID=D('.25')

def subsets(seq):
    return tuple(tuple(x) for n in range(len(seq)+1) for x in combinations(seq,n))

@lru_cache(None)
def grouped_profiles(groups):
    with localcontext() as ctx:
        ctx.prec=50
        masks=[];tail=[D(0)]
        for q in odd_primes:
            if q>13:tail.append(tail[-1]+D(q).ln()-D('1e-37'))
        for g in subsets(P):
            l=sum((D(q).ln()-D('1e-37') for q in g),D(0));w=D(1)
            for q in g:w=w*(3-D(1)/(q-2))+D('1e-37')
            pattern=tuple(tuple(q for q in G if q in g) for G in groups)
            masks.append((pattern,l,w))
        keys=tuple((G,g) for G in groups for g in subsets(G))
        current={key:D(0) for key in keys};M={key:[] for key in keys}
        for j in range(1002):
            v=(j+1)*GRID
            for pattern,l,w in masks:
                u=v-l
                if u<0:continue
                k=bisect_right(tail,u)-1;assert k<len(tail)-1
                value=(w if not k else w*(3-1/((u/k).exp()-2))**k)*(1+D('1e-34'))
                for G,g in zip(groups,pattern):current[G,g]=max(current[G,g],value)
            for key in keys:M[key].append(current[key])
        plus=[(j*GRID).exp() for j in range(1003)];minus=[(-j*GRID).exp() for j in range(1003)]
        data={}
        for key,values in M.items():
            A=[D(0)];B=[D(0)];C=[D(0)]
            for j,w in enumerate(values):
                A.append(A[-1]+w*(plus[j+1]-plus[j]));B.append(B[-1]+w*GRID);C.append(C[-1]+w*(minus[j]-minus[j+1]))
            data[key]=(tuple(values),tuple(A),tuple(B),tuple(C),tuple(plus),tuple(minus))
        return data

@lru_cache(None)
def primitive(groups,key,v):
    data=grouped_profiles(groups)[key]
    values,A,B,C,plus,minus=data
    assert 0<=v<=250
    j=int(v/GRID);w=values[j]
    return A[j]+w*(v.exp()-plus[j]),B[j]+w*(v-j*GRID),C[j]+w*(minus[j]-(-v).exp())

@lru_cache(None)
def abc(groups,key,l,u):
    w=grouped_profiles(groups)[key][0][int(u/GRID)]
    aa,bb,cc=primitive(groups,key,l);a,b,c=primitive(groups,key,u)
    return w*u.exp()+max(D(0),a-aa),w+max(D(0),b-bb),w*(-u).exp()+max(D(0),c-cc)

def middle_vectors_grouped(S,E,t,k0,k1,delta,b,a,outer_fn,excluded_outer=None,groups=((3,5),(3,7),(5,7))):
    with localcontext() as ctx:
        ctx.prec=50
        S,E,t,k0,k1,delta,b,a=map(D,(S,E,t,k0,k1,delta,b,a))
        assert 220<=S<=E<=350 and S/3>=72 and b*S>=72 and 0<k0<k1<t<D('.5')
        assert D('.001')<=delta<=D('.015') and (delta<=D('.01') or E<=230)
        assert D('.090')<=a<b<D(1)/3
        groups=tuple(tuple(sorted(g)) for g in groups)
        assert groups and all(len(g)==len(set(g)) and set(g)<=set(P) for g in groups)
        gamma=(delta+(-b*S).exp()).sqrt();log2=D(2).ln();root=(-S/2).exp();pad=D('1e-29')
        @lru_cache(None)
        def O(g,v):
            if v<0:return D(0)
            old=D('2.05')*(1+3*v/2+3*v*v/8+v**3/48)
            candidates=[old]
            if outer_fn is not None:candidates.append(outer_fn(v))
            if excluded_outer:
                for p in g:
                    if p in excluded_outer:candidates.append(excluded_outer[p](v))
                if g in excluded_outer:candidates.append(excluded_outer[g](v))
            return min(candidates)
        data=grouped_profiles(groups)
        w=lambda G,g,v:data[G,g][0][int(v/GRID)]
        vectors=[];count=int(((k1-k0)*E/log2).to_integral_value(rounding=ROUND_CEILING));lo,hi=k0*S,k1*E
        for G in groups:
            subs=tuple((g,D(prod(g)),D(prod(g)).sqrt()) for g in subsets(G))
            C0=Cm=Cp=D(0)
            for j in range(count):
                low=k0*S+j*log2;high=k0*E+j*log2;v=t*E-low
                for g,p,sqrtp in subs:
                    mo=w(G,g,high+log2)*O(g,v)
                    C0+=mo*(4*(high-S/2).exp()/p+gamma*(-low).exp());Cm+=2*mo/sqrtp;Cp+=2*gamma*mo/sqrtp
            vectors.append(tuple(q*(1+pad)+pad for q in (C0,Cm,Cp)))
            for strips in range(1,16):
                C0=Cm=Cp=D(0)
                for j in range(strips):
                    l=lo+(hi-lo)*j/strips;u=lo+(hi-lo)*(j+1)/strips;v=t*E-l
                    for g,p,sqrtp in subs:
                        A,B,C=abc(groups,(G,g),l,u);o=O(g,v)
                        C0+=o*(root*A/p+gamma*C);Cm+=o*B/sqrtp;Cp+=o*gamma*B/sqrtp
                vectors.append(tuple(q*(1+pad)+pad for q in (C0,Cm,Cp)))
        return tuple(vectors)

if __name__=='__main__':
    V=middle_vectors_grouped(222,223,'.418','.17','.23','.009','.3332','.093',None,groups=((3,5),))
    assert len(V)==16 and all(min(row)>0 for row in V)
    print('16 complete two-prime group vectors')
