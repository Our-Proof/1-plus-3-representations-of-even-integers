"""Rational lower bounds on each disjoint family in the low-end dyadic windows."""
from fractions import Fraction as F
from math import ceil,floor

Xmin=2*10**18;eps=F(108763933,Xmin); eta=F(24334,10**6)
aux=(17,19,23,29,31,37,41,43,47,53,59,61,67,71,73)
levels={19:(18,13),23:(22,10),29:(28,7),31:(30,7)}
# For y in [1,2], log y = 2 sum u^(2j+1)/(2j+1), u=(y-1)/(y+1).
# The geometric remainder gives fully rationally directed logarithms.
def small_log(x):
    u=(x-1)/(x+1);n=25
    lo=2*sum(u**j/j for j in range(1,2*n,2))
    return lo,lo+2*u**(2*n+1)/((2*n+1)*(1-u*u))
def log(x):
    x=F(x);k=0
    while x>=2:k+=1;x/=2
    while x<1:k-=1;x*=2
    l,h=small_log(x);l2,h2=small_log(F(2))
    return l+k*(l2 if k>=0 else h2),h+k*(h2 if k>=0 else l2)
def decimals(f):
    return (f.numerator*10**12//f.denominator)/10**12
def main():
    # The lower endpoint is X/101 and is above exp(37), the unscaled one above exp(42).
    assert log(F(Xmin,101))[0]>37 and log(Xmin)[0]>42
    up=lambda r: F(ceil((67+log(r)[1])*10**8),10**8)
    span=[up(F(8+j,8*101)) for j in range(1,9)]
    fraction=F(2,1+F(2,Xmin))
    primary=fraction*F(276,101)*(F(1,8)-eps-4*eta/37**3)*sum(1/u for u in span)
    extra101=fraction*2*((1-eps)/100-F(3,160*42))/up(2)
    print('dyadic primary (276), disjoint 101-divisibility family and combined',*(decimals(v) for v in (primary,extra101,primary+extra101)))
    assert primary>F(2,23) and primary+extra101>F(7,80)
    total=primary+extra101; no101=primary
    for i,q in enumerate(aux[1:],1):
        K,c=levels.get(q,(31,6))
        miss=q-1-K
        totalbad=F(miss,q-1); terms=miss
        for r in aux[:i]:
            num=K-K//r
            totalbad+=F(num,(q-1)*(r-1));terms+=num
        # At this fixed q, the single full interval is used. Each excluded reduced
        # AP is charged using both endpoints of the BMOR upper estimate.
        good=(1-eps)*(1-totalbad)-3*eta/37**3-F(3*terms,160*37)
        assert good>0
        plus=fraction*F(c,101)*good/span[-1]
        total+=plus;no101+=plus
        print('q, retained theta fraction, addition per even, accumulated including/excluding multiples of 101',q,decimals(good),decimals(plus),decimals(total),decimals(no101))
    assert total>F(51,500) and no101>F(1,10)
if __name__=='__main__':main()
