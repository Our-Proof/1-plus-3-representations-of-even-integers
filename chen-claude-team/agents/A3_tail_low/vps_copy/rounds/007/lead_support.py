"""Upper Rosser support, using a single parity and exact log2 cell labels."""
from math import comb, isqrt

def upper_support(T=1_500_000, k=72):
    scale = 64
    # H0=T^(k/16); d < (3/25)H0. Both thresholds in 64*log2 coordinates.
    Dpower = T**(k*scale//16)
    check = Dpower.bit_length()
    limit = ((3**scale)*Dpower//(25**scale)).bit_length()
    sieve = bytearray([1])*(T+1)
    for p in range(2,isqrt(T)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((T-p*p)//p+1)
    groups = {}
    for p in range(3,T+1,2):
        if sieve[p]:
            b = (p**scale).bit_length()-1
            groups[b] = groups.get(b,0)+1
    lane = 128
    radix = 1 << lane
    count_bound = limit+limit//min(groups)+2
    assert count_bound < lane*scale
    trunc = (1 << (lane*limit))-1
    ways = [1,0]
    for b, number in sorted(groups.items(),reverse=True):
        new = ways.copy()
        for j in range(1,min(number,(limit-1)//b)+1):
            multiplicity = comb(number,j)
            shift = lane*j*b
            for parity in (0,1):
                h = j if (parity+j)%2 else j-1
                ceiling = limit-j*b
                if h:
                    ceiling = min(ceiling,check-(h+2)*b)
                if ceiling>0:
                    prefix = ways[parity] & ((1 << (lane*ceiling))-1)
                    new[(parity+j)%2] += (prefix*multiplicity)<<shift
        ways = [w & trunc for w in new]
    result = sum(ways)%(radix-1)
    print("T, k/16 numerator, log grid, occupied bins, accepted upper support bound")
    print(T,k,limit,len(groups),result)
    assert result<10**23
    return result

if __name__=='__main__':
    upper_support()
