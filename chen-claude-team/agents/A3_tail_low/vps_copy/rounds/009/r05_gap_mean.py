"""Directed AP counts of genuine empty probes and the short-interval mean-square threshold."""
from collections import Counter
from decimal import Decimal as D,localcontext
from fractions import Fraction as F
from math import ceil,floor,gcd,isqrt
from r05_probe import W,rows,wheel_limits,wheel,starts,MASK,BAD

A=4*10**18; B=401*10**16; q=W; phi=5760; h=B-A
span=12004; den=F(1071,25)
J=h//(2*q)
known_good=235740745815


def prime_window():
    mass=F(h,phi)/den
    power_cap=32*(2003000000//q+1)+2000000
    err=5120000000
    single_low=ceil(mass-err-power_cap)
    single_high=floor((mass+err)*den/F(4282,100))
    return single_low,single_high


def histogram(balanced=False, ordinary_only=False, requested=None):
    pop=wheel_limits(10,1); count=Counter(); second=Counter()
    for s in range(W):
        if ordinary_only and gcd(s,W)!=1:continue
        seq=rows(s,10,pop)
        assert len(seq)>=2
        if balanced:
            shift=(3-s)*pow(2,-1,W)%W
            ok=wheel>>shift&MASK
            candidates=starts(MASK&~(ok&BAD),10)&(pop>>shift)
            possibilities={}
            while candidates:
                j=(candidates&-candidates).bit_length()-1
                assert ((ok>>j)&1023).bit_count()==1
                d=3+2*(j+((ok>>j)&1023).bit_length()-1)
                possibilities.setdefault(d,[]).append(j)
                candidates&=candidates-1
            d=min(possibilities,key=lambda v:(count[(s-v)%W],v))
        else:
            j=seq[0]
            d,=[3+2*k for k in range(j,j+10) if gcd(s-3-2*k,W)==1]
        count[(s-d)%W]+=1
        if balanced:
            potential=[v for v,js in possibilities.items() if max(abs(js[-1]-possibilities[d][0]),abs(possibilities[d][-1]-js[0]))>=872]
        else:
            potential=[next(3+2*k for k in range(j,j+10) if gcd(s-3-2*k,W)==1) for j in seq[1:]]
        offers={}
        for d2 in potential:
            if (d-d2)%17:
                r=(s-d2)%W
                a=r+W*((d-d2-r)*pow(W,-1,17)%17)
                assert gcd(a,W*17)==1
                offers[a]=min(d2,offers.get(a,d2))
        if offers:
            a=min(offers,key=lambda r:(second[r],r)) if balanced else next(iter(offers))
            second[a]+=1
            if requested is not None and requested%W==s:
                selected=offers[a] if (requested-d)%17==0 else d
                print('requested point, baseline/backup/chosen offsets, single large value',requested,d,offers[a],selected,requested-selected)
    assert sum(count.values())==(phi if ordinary_only else W)
    return count,second


def statistics():
    lo,hi=prime_window()
    print('single test / AP (lower, upper)',lo,hi)
    print('both singleton probes empty, including correctly represented points',J-2*hi,known_good-2*hi)
    print('all targets that pass the one specified prime test, direct rows',W*lo)
    with localcontext() as ctx:
        ctx.prec=65
        t=D(14);a0=D(A-span)/B
        logterm=(D('2.0001')*B/t).ln()
        allowance=D('2.5571')*t*B*logterm**2
        debit=3*(28-t)*(a0*t)**2
        print('three 13-slot windows, global scalar bound over actual AP population',allowance/debit/(J+1))
        best=4*D('2.5571')*a0*B*(D('2.0001')*B*a0/span).ln()**2/(D(span)**2*(J+1))
        assert best>990
        print('idealized entire empty support, lower bound on scalar bound / AP size',best)
        delta=D('1e-13')
        global_negative=D('2.5571')*(D('2.0001')/delta).ln()**2/(delta*(h+span))
        assert global_negative>D('2.39856')
        print('whole local negative part: minimum of global allowance / maximum attainable contribution',global_negative)
        assert D(A-span).ln()>D('42.82') and D(B).ln()<D('42.84')
        # Lee, Theorem 4.3; x0=exp(40), Table 5. At both endpoints the
        # negative Omega2 is replaced by the less negative constant -1.64e11.
        E=(D('42.84')/(8*D('3.14159'))+D(q).ln()/(2*D('3.14159'))+D('3.877'))*2003000000*D('42.84')+2003000000*D('.000004')-D(164000000000)
        assert E<450000000000
        print('Lee per-character end bound',E)
        E17=(D('42.84')/(8*D('3.14159'))+D(q*17).ln()/(2*D('3.14159'))+D('3.877'))*2003000000*D('42.84')+2003000000*D('.000004')-D(164000000000)
        assert E17<487000000000
        print('Lee per-character end bound with 17',E17)
    def pooled(c,secondary):
        nrows=sum(c.values())
        s2=sum(n*n for n in c.values())
        print('single probe chosen classes, l2 squared, maximum class multiplicity',len(c),s2,max(c.values()))
        main=F(h-span,phi)*nrows
        sqrtup=isqrt(s2*10**12)+1
        pm=F(900000000000*sqrtup,10**6)
        power_cap=32*(2003000000//q+1)+2000000
        ans=ceil((main-pm)/den-nrows*power_cap)
        print('one specified prime test, character average',ans)
        pairs=sum(secondary.values()); s2=sum(v*v for v in secondary.values())
        sqrtup=isqrt(s2*10**12)+1
        term=F(h-span,phi*16)*pairs-F(974000000000*sqrtup,10**6)
        power_cap=64*(2003000000//(17*q)+1)+2000000
        increase=ceil(term/den-pairs*power_cap)
        print('secondary CRT rows, number of prime residues, sum squares',pairs,len(secondary),s2)
        print('disjoint extra targets from a forced composite first test',increase,'total',ans+increase)
        threshold=1000000000
        gap=F(h-span,phi*16)-den*(threshold+power_cap)
        amount=floor((F(974000000000)/gap)**2)
        covered=pairs-sum(sorted(secondary.values(),reverse=True)[:amount])
        print('secondary rows guaranteed at least a billion hits',covered)
    pooled(*histogram(True))
    print('ordinary cells only:')
    pooled(*histogram(True,ordinary_only=True))


if __name__=='__main__':
    import sys
    if len(sys.argv)>1:
        point=int(sys.argv[1])
        assert point%2==0 and A<point<=B
        histogram(True,requested=point)
    else:statistics()
