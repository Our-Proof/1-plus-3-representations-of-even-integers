"""Use a small directed Decimal log table and exact integer log series at each endpoint."""
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR
from functools import lru_cache
from r09_divisor_decimal import CAP,HIGH,LOW,MODULI,cofactor_primes,near,down,up

UNIT=10**45


def ceildiv(a,b):
    return -(-a//b)


@lru_cache(None)
def grid(j):
    # j/1024 is represented exactly by the default 28-digit context.
    center=near.ln(Decimal(j)/1024)
    lower=down.multiply(near.next_minus(center),UNIT)
    upper=up.multiply(near.next_plus(center),UNIT)
    return (int(lower.to_integral_value(rounding=ROUND_FLOOR)),
            int(upper.to_integral_value(rounding=ROUND_CEILING)))


def approx(x,a,lower):
    k=x.bit_length()-1
    j=(1024*x)>>k
    d=j<<k
    n=1024*x-d
    # log x = k log 2 + log(j/1024) + log(1+n/d), where 0<=n/d<1/1024.
    lo=hi=0
    power=den=1
    for i in range(1,9):
        power*=n
        den*=d
        low=power*UNIT//(i*den)
        high=ceildiv(power*UNIT,i*den)
        if i%2:
            lo+=low
            hi+=high
        else:
            lo-=high
            hi-=low
    hi+=ceildiv(power*n*UNIT,9*den*d)
    log_lo,log_hi=grid(j)
    log2_lo,log2_hi=grid(2048)
    t=hi+log_hi+k*log2_hi if lower else lo+log_lo+k*log2_lo
    den=1000*t**3
    num=x*UNIT*(1000*t*t+1000*t*UNIT+a*UNIT*UNIT)
    return num//den,ceildiv(num,den)


def main():
    weak=sharp=count=0
    for c in cofactor_primes(CAP):
        if any(c%d==0 for d in MODULI):
            continue
        count+=1
        x,y=(LOW-1)//c,HIGH//c
        lf,lc=approx(y,2000,True)
        uf,uc=approx(x,2334,False)
        weak+=lf-uc
        sharp+=lc-uf
    print(count,weak,sharp,weak-257,sharp-257)
    assert (count,weak,sharp)==(78214,648625205928370,648625206084798)


if __name__=='__main__':
    main()
