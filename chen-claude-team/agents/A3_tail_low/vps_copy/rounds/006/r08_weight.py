"""Upper weight of bad prime candidates, with exact short-product subtraction."""
from bisect import bisect_right
from decimal import Decimal
from fractions import Fraction
from functools import lru_cache
import json
from pathlib import Path
import sys
from r08_23 import A,B,Z
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'004'))
from r08_p2_fine import bounds, prime_list

SCALE=10**6

@lru_cache(None)
def upper_weight(t,denominator=Fraction(43)):
    # e**(43 * k/scale)>t certified by a finite positive Taylor sum.
    k=int(Decimal(t).ln()*SCALE*denominator.denominator/denominator.numerator)+1
    term=Fraction(1)
    total=term
    for n in range(1,140):
        term*=denominator*Fraction(k,SCALE*n)
        total+=term
    assert total>t
    return k

def guaranteed_small(ps,aux,shape=100,extended=False,provided=None,levels=16):
    # Use disjoint, strictly increasing bins for a,b,c. b and c are true
    # prime bins counted exactly. For a retain only complete bins up to t.
    ends=[Z]
    limit=3_000_000 if extended else 2_000_000
    while ends[-1]<limit:
        ends.append(min(limit,33*ends[-1]//32))
    n=len(ends)
    low=bisect_right(ps,Z)
    ix=[bisect_right(ps,x) for x in ends]
    # For every b,c, at most one unit residue for a is forbidden per q.
    union_upper=[0]*n
    for q in aux:
        count=[0]*q
        j=low
        for i,u in enumerate(ix):
            for a in ps[j:u]:
                count[a%q]+=1
            j=u
            union_upper[i]+=max(count)
    lower=[max(0,i-low-u) for i,u in zip(ix,union_upper)]
    if provided is not None:
        assert provided[0]==ends
        lower=[max(a,b) for a,b in zip(lower,provided[1])]
    cends=ends[:]
    ccounts=ix[:]
    if extended:
        # Keep the rank of each prime c. A cumulative lower count assigns
        # its virtual upper endpoint at least as large as the real c.
        while cends[-1] < 2*(A-2)//((shape+2)*Z**2):
            x=33*cends[-1]//32
            cends.append(x)
            k=x.bit_length()-1
            a=Fraction(x-2**k,x+2**k)
            loghi=k*Fraction(693148,10**6)+2*(sum(a**j/j for j in (1,3,5,7,9))+a**11/(11*(1-a*a)))
            ccounts.append(max(ccounts[-1],int(x/(loghi-1))))
    totals=[]
    for j in range(1,levels):
        H=j*2*(A-2)//(levels*(shape+2))
        count=0
        for b in range(1,n):
            for c in range(b+1,len(cends)):
                t=min(ends[b-1],H//(ends[b]*cends[c]))
                if t<=Z: break
                count+=lower[bisect_right(ends,t)-1]*(ix[b]-ix[b-1])*(ccounts[c]-ccounts[c-1])
        totals.append(count)
    return totals

def weighted(U,small,prefixes,top_weight,denominator=Fraction(43)):
    # The majorant is constant over the low-m contribution where the
    # additional trapezoid correction is evaluated.
    raw=top_weight*U
    old=top_weight
    for cutoff,pop in prefixes:
        w=min(old,upper_weight(B-cutoff,denominator))
        raw-=(old-w)*max(0,U-pop)
        old=w
    for j,pop in enumerate(small,1):
        above=min(top_weight,(j+1)*SCALE//16)
        raw-=max(0,above-j*SCALE//16)*pop
    return (raw+SCALE-1)//SCALE

def main():
    ps=prime_list(2_000_000)
    cuts=[j*B//8 for j in range(1,8)]
    # Histograms count m<C+1, which is m<=C. A four-factor gross
    # upper bound can be fed to the same cumulative upper envelopes.
    prefix=[(c,total) for c,z,u3,u4,total in bounds(Z,[c+1 for c in cuts],ps)]
    prefix=[(c-1,total) for c,total in prefix]
    top=upper_weight((100*(B-2)+101)//102)
    print('prime weight cap, prefix counts',top,prefix)
    for base,cut,U in [(19,19,13045938876882540+21416841962),
                       (17,89,11648737255882540+21416841962),
                       (13,83,10080402702882540+21416841962)]:
        aux=[p for p in ps if base<p<=cut]
        small=guaranteed_small(ps,aux)
        bound=weighted(U,small,prefix,top)
        print('base, auxiliary cutoff, gross ceiling, weighted ceiling, saving',base,cut,U,bound,U-bound)
        print('guaranteed admissible small triples',small)

    # Match the improved T=32, 42.84 denominator of r05 for 11#.
    shape=32
    denominator=Fraction(4284,100)
    cap=upper_weight((shape*(B-2)+shape+1)//(shape+2),denominator)
    assert 15*2*(A-2)*8 < B*16*(shape+2)  # all short corrections below first grid knot
    results=json.loads(Path(__file__).with_name('r08_mask_results.json').read_text())
    aux=[p for p in ps if 11<p<=83]
    small=guaranteed_small(ps,aux,shape)
    for q,(triple,_) in results['11']['maskBins'].items():
        U=int(triple)+21416841962
        print('11#, T32 branch, gross, weighted',q,U,weighted(U,small,prefix,cap,denominator))


if __name__=='__main__':
    main()
