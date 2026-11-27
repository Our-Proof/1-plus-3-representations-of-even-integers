"""Exact numbers of N in every divisor mask in the finite 23#-window."""
from collections import Counter
from math import prod

A,B=4*10**18,401*10**16
P=223092870
Q=(29,31,37,41,43,47,53,59,61,67,71,73,79,83,89)
def masks():
    multiples=[P]
    for q in Q:multiples += [q*m for m in multiples]
    counts=[B//m-(A-1)//m for m in multiples]
    for j in range(len(Q)):
        for mask in range(len(counts)):
            if not mask&(1<<j): counts[mask]-=counts[mask|(1<<j)]
    assert min(counts)>=0 and sum(counts)==B//P-(A-1)//P
    actual=Counter(mask.bit_count() for mask,v in enumerate(counts) if v)
    necessary=Counter(mask.bit_count() for mask,v in enumerate(multiples) if v<=B)
    a=(A+P-1)//P
    b=B//P
    # Also check the complete period by unsigned-integer Euler factors.
    period=prod(Q)
    complete=[prod((q-1) for j,q in enumerate(Q) if not (m>>j)&1) for m in range(1<<len(Q))]
    assert sum(complete)==period
    print('period of k=N/P, whole 0-mask multiplicity',period,complete[0])
    print('quotient interval, targets, empty mask',a,b,sum(counts),counts[0])
    print('number of masks necessary/attained',sum(necessary.values()),sum(actual.values()),actual)
    return counts
if __name__=='__main__':masks()
