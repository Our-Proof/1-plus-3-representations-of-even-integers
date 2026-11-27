"""Directed local density bounds for every high-end interval of a given relative length."""
from r05_dyadic import F, Xmin, eta, ceil, log, decimals
s=82; U=200; T=F(878453893202673938,176478883818237)
C=F(1320324,10**6)
assert log(Xmin)[0]>42
def band(r,m,A):
    # X/r <= H <= X/m. A is the explicit pair-sieve constant at H.
    c=F(ceil(1000*log(r)[1]),1000)
    b=F(ceil(1000*log(1+F(1,m))[1]),1000)
    e=F(U*r,Xmin)+eta*(2*r+1)/42**3
    assert e<1
    f=max((l+b)**2/((l-c)*(l-c+A)) for l in (42,67))
    q=s*(67+b)/(1-e)+16*C*T*f/(1-e)**2
    return 2*s**2/q/(1+F(2*r,Xmin)),42-c
if __name__=='__main__':
    low=1;prev=1
    for r,A,threshold in [(10,F(15,2),36),(100,F(15,2),36),(1000,F(7),34),(10**4,F(6),31),(10**5,F(5),29),(10**6,F(4),28)]:
        f,h=band(r,prev,A);assert h>threshold
        low=min(low,f);prev=r
        print('X/r<=H<=X; r',r,'minimum ratio',decimals(low),flush=True)
        if r==1000:assert low>F(1,10)
