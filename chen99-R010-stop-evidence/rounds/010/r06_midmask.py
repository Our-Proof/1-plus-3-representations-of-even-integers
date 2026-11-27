"""Condition the middle-conductor large sieve on a single small prime.
For each p, return the entire dyadic and 15 entire Abel vectors. The p|r
and p∤r families are separately positive; Farey spacing improves by p only
in the first. Optionally use the genuinely p-free complement bound there.
"""
from decimal import Decimal as D,localcontext,ROUND_CEILING
from functools import lru_cache
from itertools import combinations
from bisect import bisect_right
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'008'))
from r06_midconductors import odd_primes
P=(3,5,7,11,13)
GRID=D('.25')

@lru_cache(None)
def conditional_profiles():
    with localcontext() as ctx:
        ctx.prec=50
        masks=[];tail=[D(0)]
        for q in odd_primes:
            if q>13:tail.append(tail[-1]+D(q).ln()-D('1e-37'))
        for n in range(6):
            for gs in combinations(P,n):
                l=sum((D(q).ln()-D('1e-37') for q in gs),D(0));w=D(1)
                for q in gs:w=w*(3-D(1)/(q-2))+D('1e-37')
                masks.append((frozenset(gs),l,w))
        # A right-end value on each quarter-grid is a nondecreasing full cap.
        M={(p,e):[] for p in P for e in (0,1)}; current={key:D(0) for key in M}
        for j in range(1002):
            v=(j+1)*GRID
            for gs,l,w in masks:
                u=v-l
                if u<0:continue
                k=bisect_right(tail,u)-1
                assert k<len(tail)-1
                value=(w if not k else w*(3-1/((u/k).exp()-2))**k)*(1+D('1e-34'))
                for p in P:
                    key=p,int(p in gs)
                    current[key]=max(current[key],value)
            for key in M:M[key].append(current[key])
        # Primitives of M(v)e^v, M(v), and M(v)e^-v on the same exact grid.
        plus=[(j*GRID).exp() for j in range(1003)]
        minus=[(-j*GRID).exp() for j in range(1003)]
        data={}
        for key,values in M.items():
            A=[D(0)];B=[D(0)];C=[D(0)]
            for j,w in enumerate(values):
                A.append(A[-1]+w*(plus[j+1]-plus[j]))
                B.append(B[-1]+w*GRID)
                C.append(C[-1]+w*(minus[j]-minus[j+1]))
            data[key]=(tuple(values),tuple(A),tuple(B),tuple(C),tuple(plus),tuple(minus))
        return data

def weight(key,v):
    assert 0<=v<=250
    return conditional_profiles()[key][0][int(v/GRID)]

@lru_cache(None)
def primitive(key,v):
    values,A,B,C,plus,minus=conditional_profiles()[key]
    assert 0<=v<=250
    j=int(v/GRID);w=values[j]
    return A[j]+w*(v.exp()-plus[j]),B[j]+w*(v-j*GRID),C[j]+w*(minus[j]-(-v).exp())

@lru_cache(None)
def abc(key,l,u):
    aa,bb,cc=primitive(key,l);a,b,c=primitive(key,u);w=weight(key,u)
    return w*u.exp()+max(D(0),a-aa),w+max(D(0),b-bb),w*(-u).exp()+max(D(0),c-cc)

def middle_vectors_split(S,E,t,k0,k1,delta,b,a,outer_fn,excluded_outer=None,primes=P):
    with localcontext() as ctx:
        ctx.prec=50
        S,E,t,k0,k1,delta,b,a=map(D,(S,E,t,k0,k1,delta,b,a))
        assert 220<=S<=E<=350 and S/3>=72 and b*S>=72 and 0<k0<k1<t<D('.5')
        assert D('.001')<=delta<=D('.015') and (delta<=D('.01') or E<=230)
        assert D('.090')<=a<b<D(1)/3
        primes=tuple(primes);assert primes and len(set(primes))==len(primes) and set(primes)<=set(P)
        gamma=(delta+(-b*S).exp()).sqrt();log2=D(2).ln();root=(-S/2).exp()
        @lru_cache(None)
        def O(p,e,v):
            if v<0:return D(0)
            old=D('2.05')*(1+3*v/2+3*v*v/8+v**3/48)
            f=(excluded_outer.get(p,outer_fn) if e and excluded_outer else outer_fn)
            return old if f is None else min(old,f(v))
        all_vectors=[];pad=D('1e-29')
        count=int(((k1-k0)*E/log2).to_integral_value(rounding=ROUND_CEILING))
        lo,hi=k0*S,k1*E
        for p in primes:
            pq=D(p);sqrtp=pq.sqrt();C0=Cm=Cp=D(0)
            for j in range(count):
                low=k0*S+j*log2;high=k0*E+j*log2;v=t*E-low
                M0=weight((p,0),high+log2)*O(p,0,v)
                M1=weight((p,1),high+log2)*O(p,1,v)
                C0+=4*(high-S/2).exp()*(M0+M1/pq)+gamma*(-low).exp()*(M0+M1)
                Cm+=2*(M0+M1/sqrtp);Cp+=2*gamma*(M0+M1/sqrtp)
            all_vectors.append(tuple(v*(1+pad)+pad for v in (C0,Cm,Cp)))
            for strips in range(1,16):
                C0=Cm=Cp=D(0)
                for j in range(strips):
                    l=lo+(hi-lo)*j/strips;u=lo+(hi-lo)*(j+1)/strips;v=t*E-l
                    A0,B0,T0=abc((p,0),l,u);A1,B1,T1=abc((p,1),l,u)
                    O0,O1=O(p,0,v),O(p,1,v)
                    C0+=root*(O0*A0+O1*A1/pq)+gamma*(O0*T0+O1*T1)
                    cross=O0*B0+O1*B1/sqrtp
                    Cm+=cross;Cp+=gamma*cross
                all_vectors.append(tuple(v*(1+pad)+pad for v in (C0,Cm,Cp)))
        return tuple(all_vectors)

if __name__=='__main__':
    V=middle_vectors_split(224,225,'.418','.170','.230','.01','.3332','.093',None)
    assert len(V)==80 and all(min(row)>0 for row in V)
    print('80 complete split vectors')
    for p in P:print(p, weight((p,0),D(50)),weight((p,1),D(50)))
