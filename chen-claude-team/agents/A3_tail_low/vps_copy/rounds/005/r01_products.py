"""Certify all-subinterval Euler product error for several choices of T."""
from decimal import Decimal as D, getcontext
from math import isqrt
getcontext().prec = 60
cuts = (750000,1000000,1500000,2000000,2500000,3000000,3500000,4000000,5000000,32000000)
T, S = cuts[0], cuts[-1]
scale, step = 1 << 100, 1024
def primes():
    root=isqrt(S)
    sieve=bytearray([1])*(root+1)
    for p in range(2,isqrt(root)+1):
        if sieve[p]:
            sieve[p*p::p]=bytes((root-p*p)//p+1)
    divisors=[p for p in range(3,root+1,2) if sieve[p]]
    for start in range(T+1,S,1<<19):
        stop=min(start+(1<<19),S)
        size=(stop-start+1)//2
        seg=bytearray([1])*size
        for p in divisors:
            first=max(p*p,((start+p-1)//p)*p)
            if first%2==0: first+=p
            idx=(first-start)//2
            if idx<size: seg[idx::p]=bytes((size-1-idx)//p+1)
        for j,on in enumerate(seg):
            if on: yield start+2*j
def loglog(x):
    return int(D(x).ln().ln()*scale)
def coefficients(n):
    x=D(n)
    a=x.ln()
    return (loglog(n),int(scale/(x*a)),int(-scale*(a+1)/(2*(x*a)**2)))
def main():
    # peak at each cut is updated before the prime mass at an eligible endpoint.
    peaks, drops = [], []
    low_sum = 0
    i=0
    anchor=-1
    for p in primes():
        while p>cuts[i] and i<len(cuts)-1:
            peaks.append(loglog(cuts[i])-low_sum)
            drops.append(0)
            i+=1
        a=T+(p-T)//step*step
        if a != anchor:
            c0,c1,c2=coefficients(a)
            anchor=a
        h=p-a
        before=c0+h*(c1+h*c2)-low_sum
        d=p-2
        mass=scale//d-(scale+2*d*d-1)//(2*d*d)
        low_sum+=mass
        after=before-mass
        for j,k in enumerate(peaks):
            peak=max(k,before)
            peaks[j]=peak
            drops[j]=max(drops[j],peak-after)
    for t,drop in zip(cuts,drops):
        # The anchor can be as low as t-step.
        f_error=D(step)**3/(6*D(t-step)**3)+D(2*(1+step+step**2))/scale
        sum_error=1/(6*D(t-2)**2)+D(2*S)/scale
        finite=D(drop)/scale+2*(f_error+sum_error)+D('1e-17')
        upper_E=max(2/(D(S).sqrt()*D(S).ln()),D('.000006836')/D(10**12).ln())
        tail=upper_E+D('.000002964')/D(t).ln()+2/D(t-2)
        eps=max(finite,tail).exp()-1
        print(t,'epsilon smaller than', (eps*10**9).to_integral_value(rounding='ROUND_CEILING'),'/ 1000000000',flush=True)
if __name__=='__main__': main()
