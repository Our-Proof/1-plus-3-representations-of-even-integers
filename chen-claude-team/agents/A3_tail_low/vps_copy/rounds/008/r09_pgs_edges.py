"""Check the six endpoint primes by recursive Lucas and the three intervening gaps."""
from functools import cache
from math import gcd,prod
from subprocess import check_output

gaps=((68068810283234182907,1724),(10**20-11,50),(101412319996363309069,1854))


@cache
def certify(n):
    if n==2:
        return 1
    # GNU factor only proposes a factorisation, verified recursively from 2.
    terms=check_output(['factor',str(n-1)],text=True).strip().split()[1:]
    fs=list(map(int,terms))
    assert prod(fs)==n-1 and all(2<=q<n for q in fs)
    for q in set(fs):
        certify(q)
    for a in range(2,1000):
        if pow(a,n-1,n)==1 and all(gcd(pow(a,(n-1)//q,n)-1,n)==1 for q in set(fs)):
            return a
    raise AssertionError(n)


def composite(n):
    if n%2==0:
        return n>2
    # Exhibiting failure of Fermat or a nontrivial gcd suffices unconditionally.
    return any(1<gcd(a,n)<n or pow(a,n-1,n)!=1 for a in (2,3,5,7,11,13,17,19,23,29,31,37))


if __name__=='__main__':
    for p,g in gaps:
        print(p,p+g,g,certify(p),certify(p+g),flush=True)
        assert all(composite(n) for n in range(p+1,p+g))
    print('distinct Lucas nodes (including 2):',certify.cache_info().currsize)
