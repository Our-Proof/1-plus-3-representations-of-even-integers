"""Independent arithmetic checks for the matching count and explicit failure of all fixed small lists."""
from fractions import Fraction as F
from math import prod,ceil,floor,gcd
from functools import cache
from pathlib import Path
import json

A=4*10**18;B=401*10**16; W=15015; Q=101*W;D=108763933
pmin=ceil((F(B-A-D,101)-F(24334*(A+B),10**6*101*38**3))/F(3823,100))
pmax=floor((F(B-A+D,101)+F(24334*(A+B),10**6*101*38**3))/F(3821,100))

def verify():
    from decimal import Decimal as Dec,localcontext
    with localcontext() as ctx:
        ctx.prec=60
        assert (Dec(A-D)/101).ln()>Dec('38.21') and (Dec(B)/101).ln()<Dec('38.23')
    print('range for fixed-success count at multiplicity 276',276*pmin,276*pmax)
    print('remaining possible targets excluded by this one test', (B-A)//2-276*pmax)
    for k in (1,2,3,4,5,6):
        step=2*Q*prod((17,19,23,29,31,37)[:k])
        n=(B-A)//step
        print('tests, CRT period, minimum misses per cell and over ordinary cells',k,step,n,576000*n)
    nodes=json.loads(Path(__file__).with_name('r05_lucas.json').read_text())
    @cache
    def prime(n):
        if n==2:return True
        a,fs=nodes[str(n)]
        assert 1<a<n and prod(fs)==n-1 and all(2<=q<n and prime(q) for q in fs)
        assert pow(a,n-1,n)==1 and all(gcd(pow(a,(n-1)//q,n)-1,n)==1 for q in set(fs))
        return True
    n=4005000000792210422;d=6066061;e=69759691
    assert gcd(n,W)==1 and (n%W,n%101)==(2,1)
    assert (n-d)//101==17*2332556785548133 and (n-d)%101==0
    assert (n-e)//101==19*2087024492299349 and (n-e)%101==0
    assert all(prime(q) for q in (n-199,199,d,e))
    assert prime.cache_info().currsize==1+len(nodes)
    print('independently verified Lucas primes for the ordinary failed probe',len(nodes)+1,n,n-199,199)
if __name__=='__main__':verify()
