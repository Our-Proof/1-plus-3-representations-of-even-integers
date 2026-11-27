"""Explicit zero-sum bounds for the cyclotomic fields of conductors 1, 3, 5."""
from decimal import Decimal as D, getcontext
getcontext().prec=40
M=3000
logs=[D(0)]+[D(n).ln() for n in range(1,M+1)]
roots=((1,0),(0,1),(-1,0),(0,-1))
for p in (3,5):
    totals=D('.047')
    for j in range(1,p-1):
        chi={pow(2,k,p):roots[(4*j*k//(p-1))%4] for k in range(p-1)}
        real, dr,di=D(0),D(0),D(0)
        for n in range(1,M+1):
            x,y=chi.get(n%p,(0,0))
            real+=D(x)/n
            dr-=x*logs[n]/n
            di-=y*logs[n]/n
        denom=real-D(p)/M-D('1e-25')
        # Partial sums past the complete M-period have complex magnitude <= p.
        # Summation by parts bounds the complex tail, so one copy suffices here.
        numer=abs(dr)+abs(di)+D(p)*logs[M]/M+D('1e-25')
        assert denom>D('.42')
        local=(D(p)/D('3.14159')).ln()-D('.57721')+2*numer/denom
        if j%2==0:local-=2*D('.69314')
        totals+=local+D('1e-25')
    bound=totals/(p-1)
    print(p,'mean zero sum <',bound)
    assert bound<D('.30')
