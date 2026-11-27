"""Positive coefficient convolution for a continuum of log N values."""
from decimal import Decimal as D, ROUND_CEILING, getcontext
from math import factorial
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "007"))
from r01_adaptive import eta

getcontext().prec = 52
one = 1 << 60
word = 176
radix = 1 << word
minus = (1 << 85) - 1
step = D(".5")
log_t = D(1500000).ln()
eps = D(".000047127")
guard = D("1e-28")


def ceil(x):
    return int(x.to_integral_value(rounding=ROUND_CEILING))


def band(low, high, upper):
    low, high = D(low), D(high)
    a, c, depth = D(".093"), D(".22"), D(".474")
    beta = D("2.1") if upper else D(3)
    lo_t = log_t * low / high
    q_extra = int(upper)
    q_min = a * low if upper else 0
    max_log = max(depth * low - lo_t, a * low) if not upper else depth * low - lo_t
    max_num = ceil((max_log - q_min) / lo_t)
    max_label = ceil(max_log / step) + max_num + q_extra + 2
    ones = ((radix ** max_label) - 1) // (radix - 1)
    clip = ones * minus
    guard_lanes = ones * (2**153-1)
    centres = [0] * (max_num + 1)
    if upper:
        for k in range(1, ceil(c * low / step) + 1):
            left, right = max(a*low,(k-1)*step), min(c*low,k*step)
            if left >= right: continue
            mass = ((right/left).ln()+2/low**2)/(1-(-a*low).exp())+guard
            centres[0] += ceil(mass*one) << (k*word)
    else:
        centres[0] = one
    for k in range(ceil(a*low/step), int(lo_t/step), -1):
        left, right=max(lo_t,(k-1)*step), min(a*low,k*step)
        if left >= right: continue
        m = (right/left).ln()+(1+eps).ln()+guard
        take = [0] * (max_num+1)
        for j in range(max_num+1):
            # Original donor word is <2^85, mass multiplier is <2^61.
            m_j=one if j==0 else ceil(one*(m**j)/factorial(j)+guard)
            for n in range(max_num+1-j):
                if not centres[n]: continue
                new=n+j
                lim = ceil(max_log/step+guard) + new + q_extra - j*k
                if j:
                    tested = j if new%2==upper else j-1
                    if tested:
                        lo_after = 3*left/step+(tested-1)*(k-1)-n-q_extra
                        lim = min(lim,ceil(depth*low/step-lo_after+guard)-1)
                if lim<0: continue
                donor=centres[n] & ((1 << (word*(lim+1)))-1)
                take[new] += (m_j * donor) << (j*k*word)
        for n,v in enumerate(take):
            rounded = v + ones*(one-1)
            assert not (rounded & ~guard_lanes)
            centres[n] = (rounded>>60) & clip
    norm=(1+eps)*a*low/lo_t
    guaranteed=(D(".5")-depth)*low-beta*low.ln()+log_t-guard
    assert D(".5")-depth>beta/low
    main=number=D(0)
    for k in range(max_label):
        x = D(".5")-k*step/low
        cap = max(guaranteed,min(x*low,x*high)-beta*high.ln()-guard)
        density = min(D(0),D("84.233")-cap,D("14.483")-cap/4).exp()
        for parity in (0,1):
            total=sum((v>>(k*word))%radix for v in centres[parity::2])
            med_upper = (parity==0) if upper else (parity==1)
            main+=D(total)/one*eta(cap,med_upper)
            number+=D(total)/one*density
    fee=(1+2/low)*D("1.000000001")/(2*a) if upper else D("1.000000001")/a
    charge=number*D("1.675")*low**(2-beta)/(D(".74")*(1+upper))
    return main*norm*fee+charge+D("1e-17")


if __name__=="__main__":
    from argparse import ArgumentParser
    parser=ArgumentParser()
    parser.add_argument("ends",nargs="+",type=int)
    args=parser.parse_args()
    for lo,hi in zip(args.ends,args.ends[1:]):
        lower=band(lo,hi,False); upper=band(lo,hi,True)
        print(lo,hi,lower,upper,lower+upper,flush=True)
