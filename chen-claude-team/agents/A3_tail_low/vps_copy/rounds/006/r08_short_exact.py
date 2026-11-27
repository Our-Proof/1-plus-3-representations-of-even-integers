"""Exact linear integration of the short-product trapezoid loss."""
import json,sys
from pathlib import Path
from bisect import bisect_right
from itertools import accumulate
from fractions import Fraction
from r08_weight import A,B,Z,prime_list,upper_weight
root=Path(__file__).parent
S=10**6

def edges(d=128):
    e=[Z]
    while e[-1]<3_000_000:e.append(min(3_000_000,e[-1]+e[-1]//d))
    return e

def loss(p,d=128,T=32,extra_base=0,prime_floor=7,custom=0,denominator=Fraction(4284,100)):
    ps=prime_list(3_000_000);e=edges(d)
    name=f'r08_5x_short_7_{custom}.json' if custom else f'r08_7x_short_{d}.json'
    data=json.loads((root/name).read_text())
    assert data['edges']==e
    rest=[row for q,row in data['counts'].items() if int(q)!=p]
    floor=[max(0,v-sum(row[i] for row in rest)) for i,v in enumerate(data['base'])]
    if extra_base:
        assert p!=17 and extra_base==17
        data3=json.loads((root/f'r08_7x_short3_{d}.json').read_text())
        assert data3['edges']==e
        rest3=[row for q,row in data3['counts'].items() if int(q)!=p]
        for i,x in enumerate(e):
            if x>=1_600_000:break
            floor[i]=max(floor[i],data3['base'][i]-sum(row[i] for row in rest3))
    if prime_floor<7 and not custom:
        # Extra local prohibition at the unit q=7. Global row maxima are
        # conservative after any other exclusions have already been applied.
        hist=[0]*7
        pos=bisect_right(ps,Z)
        for i,u in enumerate(e):
            while pos<len(ps) and ps[pos]<=u:
                hist[ps[pos]%7]+=1;pos+=1
            floor[i]=max(0,floor[i]-max(hist))
    L=list(accumulate(floor,max))
    H=[0]
    for i in range(1,len(e)):
        H.append(H[-1]+e[i]*(L[i]-L[i-1]))
    bix=[bisect_right(ps,u) for u in e]
    ce=e[:];cx=bix[:]
    while ce[-1]<2*(A-2)//((T+2)*Z*Z):
        x=ce[-1]+ce[-1]//d
        ce.append(x)
        k=x.bit_length()-1;a=Fraction(x-2**k,x+2**k)
        hi=k*Fraction(693148,10**6)+2*(sum(a**j/j for j in (1,3,5,7,9))+a**11/(11*(1-a*a)))
        cx.append(max(cx[-1],int(x/(hi-1))))
    cap=upper_weight((32*(B-2)+33)//34,denominator)
    if T<32:
        # The reference monotone envelope is still for T=32. Use its minimum
        # over the entire larger short-product range of the new taper.
        x=B-(2*(A-2)+(T+1))//(T+2)
        k=x.bit_length()-1
        a=Fraction(x-2**k,x+2**k)
        loglo=k*Fraction(693147,10**6)+2*sum(a**j/j for j in (1,3,5,7,9))
        cap=min(cap,int(S*loglo/denominator))
    numerator=0
    for b in range(1,len(e)):
        bn=bix[b]-bix[b-1]
        for c in range(b,len(ce)):
            bc=e[b]*ce[c]
            upto=min(e[b-1],cap*2*(A-2)//((T+2)*S*bc))
            if upto<Z:break
            j=bisect_right(e,upto)-1
            pairs=bn*(bn+1)//2 if b==c else bn*(cx[c]-cx[c-1])
            numerator+=pairs*(cap*2*(A-2)*L[j]-(T+2)*S*bc*H[j])
    return numerator//(2*(A-2)*S)

if __name__=='__main__':
    if sys.argv[1]=='--edges':
        print(json.dumps([[u,'0'] for u in edges(int(sys.argv[2]))],separators=(',',':')))
    else: print(loss(*map(int,sys.argv[1:])))
