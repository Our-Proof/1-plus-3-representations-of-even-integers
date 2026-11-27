"""Abel summation of an arbitrary certified nonnegative step price on the q interval."""
from decimal import Decimal as D, ROUND_CEILING

def price(profile, a, c, left_endpoint, step):
    low,high=a*left_endpoint,c*left_endpoint
    assert low>=D('24.4').ln() and high>low  # Lee–Nosal (5) requires q>=24.4, not log q>=24.4
    last=int((high/step).to_integral_value(rounding=ROUND_CEILING))
    base=error=D(0)
    previous=D(0)
    def delta(x):
        return D('.12')*x*(-x/2).exp()+D('1e-28')
    for k in range(int(low/step)+1,last+1):
        l=max(low,(k-1)*step)
        h=min(high,k*step)
        if l>=h:continue
        # Convert g(q)=1/(q-1) to 1/q before bounding Mertens jumps.
        value=profile[k]/(1-(-l).exp())+D('1e-27')
        base+=value*(h/l).ln()
        error+=abs(value-previous)*delta(l)
        previous=value
    return base+error+previous*delta(high)+D('1e-20')
