"""Translate the Riesel--Vaughan pair sieve, with a certified difference histogram."""
from r05_dyadic import F, Xmin, eta, log, ceil, decimals
from math import isqrt

def histogram(limit, semiprimes):
    spf=list(range(limit+1))
    for p in range(2,isqrt(limit)+1):
        if spf[p]==p:
            for n in range(p*p,limit+1,p):
                if spf[n]==n:spf[n]=p
    anchors=[n for n in range(3,limit+1,2) if spf[n]==n or
             (semiprimes and spf[n//spf[n]]==n//spf[n])]
    # Encode the two generating functions in base 2^24 so each exact
    # coefficient (at most len(anchors)) remains in one digit.
    digit=3
    fw=bytearray(digit*(limit+1));rev=fw.copy()
    for a in anchors:
        fw[digit*a]=1
        rev[digit*(limit-a)]=1
    c=int.from_bytes(fw,'little')*int.from_bytes(rev,'little')
    coeff=c.to_bytes(digit*(2*limit+1),'little')
    def pairs(h):
        start=digit*(limit+h)
        return int.from_bytes(coeff[start:start+digit],'little')
    assert pairs(0)==len(anchors) and len(anchors)<256**digit
    total=0;number=0;scale=10**8
    for h in range(2,limit,2):
        n=h
        while n%2==0:n//=2
        num=den=1
        while n>1:
            prime=spf[n];num*=prime-1;den*=prime-2
            while n%prime==0:n//=prime
        count=pairs(h)
        number+=count
        total+=count*((num*scale+den-1)//den)
    assert 2*number==len(anchors)*(len(anchors)-1)
    return len(anchors),F(total,scale)

def lower(size, t, limit):
    # Two genuine source subintervals (X,1.5X-limit] and (1.5X,2X-limit].
    # Each theta error <=4 eta X / log(X)^3 and its span >= X/2-limit.
    e=2*F(limit,Xmin)+8*eta/42**3
    assert (log(F(3,2))[1]+log(2)[1])/2 < F(55,100)
    # By harmonic >= arithmetic inverse, alpha >= X(1-e)/(l+.55).
    b=F(55,100); C=F(1320324,10**6)
    bounds=[]
    for top,A in ((60,8),(67,F(83,10))):
        # f=(l+b)^2/[l(l+A)] increases for (A-2b)l>Ab.
        assert (A-2*b)*42>A*b
        denominator=size*(top+b)/(1-e)+16*C*t*(top+b)**2/(top*(top+A)*(1-e)**2)
        bounds.append(2*size**2/denominator/(1+F(2,Xmin)))
    return min(bounds)

if __name__=='__main__':
    for semi in (False,True):
        k,t=histogram(99989,semi)
        v=lower(k,t,99989)
        print('P1/P2',1+int(semi),'count',k,'weighted difference upper',str(t),'dyadic fraction >',decimals(v),flush=True)
        if not semi:
            assert k==9590 and t<80096031 and v>F(3,25)
