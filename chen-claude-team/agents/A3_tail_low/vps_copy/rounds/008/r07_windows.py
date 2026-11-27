"""Small-residue certificates for sliding windows above the Goldbach endpoint."""
from math import isqrt

A,B=4*10**18,401*10**16


def omega(n):
    for p in range(2,isqrt(n)+1):
        if n%p==0:
            return 1+omega(n//p)
    return int(n>=2)


if __name__=="__main__":
    assert 3+(B-3)//39_097_000 < 103_000_000_000 < 127_976_334_671
    for n,c,expected in ((0,1331,28),(2,1333,26),(4,3,28)):
        tail=[d for d in range(c,c+3*1476) if (n-d)%6==3]
        distance=max(next(t for t in range(0,31,2) if omega(d+t)==1) for d in tail)
        print('N mod 6, c, endpoints, max shift',n,c,tail[0],tail[-1],distance)
        assert distance == expected
    distance=max(next(t for t in (0,2,4) if omega(d+t) in (1,2))
                 for d in range(3,1553,2))
    assert distance == 4
    print('PGS anchor, maximum step to odd P2',distance)

    def good(n):
        return n >= 2 and omega(n) in (1,2)

    def failing_pair(d):
        return not good(d) and not good(d+2)

    first_three = next(d for d in range(3,2001,2)
                       if failing_pair(d) and not good(d+4))
    assert first_three == 1771
    for shift in (2,4,6,8):
        possible = [d for d in range(3,1727,2)
                    if failing_pair(d) and failing_pair(d+shift)]
        assert possible == ([1015] if shift == 8 else [])
        print('Pair-start separation and possible offsets',shift,possible)

    possible = [d for d in range(-7,2367,2)
                if failing_pair(d) and failing_pair(d+8)]
    assert possible == [1015,2365]
    single = [d for d in range(1,1553,2) if failing_pair(d)]
    assert len(single) == 31 and single[0] == 243
    print('Candidate offsets for a single failure pair, gap bound 1550',single)

    from math import gcd
    wheel = [1]+[d for d in range(3,30002,2)
                 if failing_pair(d) and gcd(2-d,15015)==1]+[30003]
    assert len(wheel)-2 == 1122
    assert max(b-a for a,b in zip(wheel,wheel[1:])) == 242
    local_previous = [d for d in range(1017,1015+1551,2)
                      if failing_pair(d) and failing_pair(d+8)]
    assert local_previous == [2365]
