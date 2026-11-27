"""Exact arithmetic for a probabilistic local-countermodel with full 89# wheel.

No sampling or scan of J is performed: the random argument is an existence
proof, certified by rational union and Markov bounds.
"""
from fractions import Fraction as F
from math import gcd, prod
from r03_ordinary import H, D, N, log_brackets
from r03_local_anchors import P, wheel_lemma, finite_bridge

B=950000
L=B**2
G=1476
Q=100000
T=2*10**10
REPAIRS=10**8


def global_gap_count():
    Q0=P[:6]
    W=prod(Q0)
    v=[int(gcd(n,W)==1) for n in range(W)]
    prefix=[0]
    for x in v+v:prefix.append(prefix[-1]+x)
    def extrema(length):
        values=[prefix[i+length]-prefix[i] for i in range(W)]
        return min(values),max(values)
    m=extrema(G)[0]
    debts=[extrema((G+q-1)//q)[1] for q in P[6:]]
    assert (W,m,sum(debts))==(30030,279,183)
    print('base wheel, minimum, remaining maximum debt, survivor minimum',W,m,sum(debts),m-sum(debts))
    return m-sum(debts)


def main():
    assert N%3 and H<N-L-2000<N+2000<H+D and 2*H>N and B*B+B<N
    m=global_gap_count()
    wheel_lemma();finite_bridge()
    lo,hi=log_brackets()
    w=prod(F(q-1,q) for q in P)
    nu=prod(F(q-1,q) for q in P if q>=5)/18
    assert w*lo>1 and 1/(w*hi)>F(19,100)
    assert 0<nu*lo<nu*hi<1
    expected=(D+1)*F(81,100)**m
    assert expected/REPAIRS<F(1,10)
    # At most (D+2)^2 pulse intervals and Q^2 reduced APs.
    hoeffding_exponent=F(2*T*T,(D+1)*44*44)
    number_events=(D+2)**2*Q**2
    assert hoeffding_exponent>200
    union_upper=F(2*number_events,2**200)  # e>2
    assert union_upper<F(1,10)
    assert expected/REPAIRS+union_upper<1
    # Outside the deterministic interior, at most two disjoint intervals.
    # Expected weight in a residue class = number of wheel units / w.
    baseline=F(2*2**len(P),w)
    inner=44*(2**22+1)
    buffers=44*4001
    ordinary=baseline+inner+buffers+(1-nu*lo)*L+T+44*REPAIRS
    johnston=2*10**9*lo**2/(8*F(22,7))
    assert ordinary<145*10**9<johnston
    # AP-specific mismatch due to primes outside V: >=97, phi(q)>=96.
    other=baseline+F(D,97*96)+max(L,44*(nu*L+2**22+2))+buffers+T+44*REPAIRS
    assert other<2*10**12
    print('B,L',B,L,'expected empty windows <=',expected.__ceil__(),
          'Hoeffding exponent >',hoeffding_exponent.__floor__())
    print('ordinary and q=2 error ceiling',ordinary.__ceil__(),
          'other q error ceiling',other.__ceil__(),'Johnston lower floor',johnston.__floor__())
    # A second population of bad complements calibrates the inner density.
    # d is an odd multiple of 25, not of 9, and >25. Conditional on the
    # wheel, these have density (1/20)*(5/6), because gcd(N,15)=1.
    b=10**7; ell=b*b
    mu=w/24
    assert gcd(N,15)==1 and H<N-ell-2000<N+2000<H+D
    assert ell+b<N
    assert nu*hi<1<(nu+mu)*lo
    # Mandatory and optional CRT errors; optional = base 25 multiples
    # minus intersection with 9 multiples, minus the possible d=25.
    inner_calibrated=44*(2**22+1+2**23+2)
    ordinary_calibrated=baseline+inner_calibrated+buffers+T+44*REPAIRS
    other_calibrated=ordinary_calibrated+F(D,97*96)+ell
    bmor_floor=F(H,840*hi)
    assert ordinary_calibrated<26*10**9<johnston
    assert other_calibrated<101*10**12<bmor_floor
    print('calibrated B,L',b,ell,'q1/2 ceiling',ordinary_calibrated.__ceil__(),
          'other AP ceiling',other_calibrated.__ceil__(),'BMOR floor',bmor_floor.__floor__())

if __name__=='__main__':main()
