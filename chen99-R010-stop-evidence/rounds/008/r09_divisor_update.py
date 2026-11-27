"""Remove only the accepted coefficient families that meet either of the new masks."""
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR
from itertools import combinations
from math import gcd, lcm
from r09_divisor_decimal import BASE,CAP,HIGH,LOW,MODULI,approximate,cofactor_primes


def main():
    totals={3570:[0,0,0],4290:[0,0,0]}
    for c in cofactor_primes(CAP):
        if any(c%d==0 for d in MODULI):continue
        tags = [d for d,forbidden in ((3570,11*13),(4290,7*17))
                if c%d==0 and gcd(c,forbidden)==1]
        if not tags:continue
        assert len(tags)==1
        lo,hi=(LOW-1)//c,HIGH//c
        lower=approximate(hi,Decimal(2),True)
        upper=approximate(lo,Decimal('2.334'),False)
        weak=int(lower.to_integral_value(rounding=ROUND_FLOOR))-int(upper.to_integral_value(rounding=ROUND_CEILING))
        sharp=int(lower.to_integral_value(rounding=ROUND_CEILING))-int(upper.to_integral_value(rounding=ROUND_FLOOR))
        row=totals[tags[0]]
        row[0]+=1
        row[1]+=weak
        row[2]+=sharp
    print('removed coefficients, removed floor-ceil/ceil-floor contributions:',totals)
    # A certificate summing only the retained coefficients subtracts their
    # original lower-bound terms, without claiming that these bound overlaps above.
    print('total removals:',tuple(map(sum,zip(*totals.values()))))
    isolated=4003*10**15
    for moduli in (MODULI,MODULI+(3570,4290)):
        def union(a,b):
            total=0
            for k in range(1,len(moduli)+1):
                for subset in combinations(moduli,k):
                    m=lcm(*subset)
                    total+=(-1)**(k+1)*(b//m-(a-1)//m)
            return total
        whole=union(BASE,HIGH)
        prefix=union(BASE,LOW-2)
        single=union(isolated-512,isolated)
        combined=whole+(LOW-2-BASE)//2+1-prefix+257-single
        print('full union, intersections and augmented union',whole,prefix,single,combined)


if __name__=='__main__':
    main()
