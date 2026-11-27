"""Forward positive integer enclosure for the two finite Rosser first-failure sums."""
from collections import defaultdict
from decimal import Decimal as D, ROUND_CEILING, getcontext
from math import ceil
from sys import argv

getcontext().prec = 52
Q = 1 << 88
PAD = D("1e-40")
EPS = D(".000047127")
T = D(1500000)


def up(x):
    return int((Q*(x+PAD)).to_integral_value(rounding=ROUND_CEILING))


def mul(a, b):
    return (a*b+Q-1)//Q


def forward(s, end, upper):
    delta, a, c = D(".25"), D(".093"), D(".21")
    z = a*s
    level = D(".492" if upper else ".496")*s
    lo0 = T.ln()*s/end-PAD
    degree = int((level-(z if upper else 0))/lo0)+2
    state = defaultdict(int)
    if upper:
        for i in range(int(z/delta)+1,ceil(c*s/delta)+1):
            left, right = max(z,(i-1)*delta), min(c*s,i*delta)
            if right>left:
                state[0,i] = up(((right/left).ln()+left*(-left/2).exp()/4)/(1-(-left).exp()))
    else:
        state[0,0] = Q
    price = 0
    for tag in reversed(range(int(lo0/delta)+1,ceil(z/delta)+1)):
        left, right = max(lo0, (tag-1)*delta), min(z,tag*delta)
        if right<=left:
            continue
        eps = EPS
        for p, k in ((5000000,'.000024261'), (3500000,'.000033310'), (2000000,'.000042861')):
            if left>D(p).ln()+PAD:
                eps = D(k)
                break
        mass = (right/left).ln()+(1+eps).ln()
        if left>=22:
            residue = lambda v: D('.12')*v*(-v/2).exp()
            mass = min(mass,((right/left).ln()+residue(left)+residue(right))/(1-(-left).exp()))
        im = up(mass)
        price_by_depth = [Q]
        weight = up((1+EPS)*z/left)
        for depth in range(1, degree+1):
            den = Q*depth
            price_by_depth.append((price_by_depth[-1]*im+den-1)//den)
        # Last test index is relative to the current bin; a nonpositive index precedes this bin.
        pass_lim = ceil((level-3*left+PAD)/delta)
        fail_floor = ceil((level-3*right-PAD)/delta)
        new = state.copy()
        for (n, b), count in state.items():
            for depth in range(1,degree-n+1):
                test = (n+depth)%2==int(upper)
                def passes(last):
                    return last<=0 or b-n-int(upper)+(last-1)*(tag-1)<pass_lim
                m = mul(count,price_by_depth[depth])
                if test and passes(depth-2) and b+(depth-1)*tag>=fail_floor:
                    price += mul(m,weight)
                if not passes(depth if test else depth-1):
                    break
                new[n+depth,b+depth*tag] += m
        state = new
    return D(price)/Q+PAD


if __name__ == "__main__":
    s, end = map(D, argv[1:3])
    print(s, end, forward(s,end,True),forward(s,end,False),flush=True)
