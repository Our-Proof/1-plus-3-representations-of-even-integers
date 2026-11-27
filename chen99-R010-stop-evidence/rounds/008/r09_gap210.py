"""Prove there are at most 3 exceptional 210-multiples among any consecutive 363."""
from functools import cache
from itertools import combinations
from math import gcd, isqrt

SPAN=363
LIMIT=30001
GAP=1724
COPRIME=210


def omega_table(limit):
    counts=bytearray(limit+1)
    increase=bytes(min(j+1,255) for j in range(256))
    for p in range(2,limit+1):
        if counts[p]:
            continue
        power=p
        while power<=limit:
            counts[power::power]=counts[power::power].translate(increase)
            power*=p
    return counts


@cache
def trial_p2(n):
    if n<2:
        return False
    for p in range(2,isqrt(n)+1):
        if n%p==0:
            q=n//p
            return all(q%d for d in range(2,isqrt(q)+1))
    return True


def main():
    omega=omega_table(LIMIT+210*(SPAN-1))
    base=[d for d in range(3,LIMIT+1,2) if gcd(d,210)==1 and omega[d]>=3]

    def exclude(shifts):
        # All shifts are positive: the earliest possible exception has index zero.
        # last=1 and LIMIT+2 are artificial blocked odd offsets for handling edges.
        last=1
        for d in base:
            if all(omega[d+210*k]>=3 for k in shifts):
                if d-last>GAP:
                    return last+2
                last=d
        return last+2 if LIMIT+2-last>GAP else None

    def check_window(start,shifts):
        # Independent direct trial division for every local certificate returned.
        targets=(0,)+shifts
        assert 3<=start<=LIMIT-GAP+2 and start%2
        return all(gcd(d,210)>1 or any(trial_p2(d+210*k) for k in targets)
                   for d in range(start,start+GAP,2))

    possible=set()
    for k in range(1,SPAN):
        start=exclude((k,))
        if start is None:
            possible.add(k)
        else:
            assert check_window(start,(k,))
    assert len(possible)==32
    tested=0
    starts=[]
    for a,b,c in combinations(sorted(possible),3):
        # The pairs based at a,b need the same length-SPAN translated certificate.
        if not {b-a,c-a,c-b}<=possible:
            continue
        shifts=(a,b,c)
        start=exclude(shifts)
        assert start is not None and check_window(start,shifts)
        tested+=1
        starts.append(start)
    assert tested==251
    assert [d for d in base if d<=1725]==[1331,1573]
    assert all(any(trial_p2(d+2*f) for f in F)
               for F in ((0,1,2),(0,4,8)) for d in range(3,1726,2))
    print('remaining distance indices:', sorted(possible))
    print('pair exclusions:',SPAN-1-len(possible),'quadruple exclusions:',tested)
    print('distinct starts for the 251 quadruples:', sorted(set(starts)))
    print('at most 3 exceptions in any 363 consecutive multiples of 210')


if __name__=='__main__':
    main()
