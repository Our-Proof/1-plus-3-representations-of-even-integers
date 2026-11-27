"""Lower bound for unfiltered true products of three distinct primes >5000 below A-5001.
No shifted-prime AP input. Uses the same cited Dusart pi lower estimates as route 02.
"""
from math import isqrt
from bisect import bisect_right
from fractions import Fraction as F
from sys import argv
H=4*10**18-5001;M=10079503918050280
S=10**24;J=32

def cdiv(a,b):return -(-a//b)
def logatanh(z):
    # z is an upper directed fixed-point value for z_real in [0,1/3].
    z2=cdiv(z*z,S);term=z;total=0
    for j in range(J):
        total+=2*cdiv(term,2*j+1)
        term=cdiv(term*z2,S)
    # Remainder at most 9/(4(2J+1)3^(2J+1)).
    return total+cdiv(9*S,4*(2*J+1)*3**(2*J+1))
LOG2=logatanh(cdiv(S,3))
def logupper(x):
    k=x.bit_length()-1;v=1<<k
    return k*LOG2+logatanh(cdiv(S*(x-v),x+v))
def pilower(x):
    assert x>60184
    u=logupper(x);a=x*S//(u-S)
    if x>88783:a=max(a,x*S*(u*u+S*u+2*S*S)//(u*u*u))
    return a

def logatanh_lower(z):
    z2=z*z//S;term=z;total=0
    for j in range(J):
        total+=2*(term//(2*j+1));term=term*z2//S
    return total
LOG2LOW=logatanh_lower(S//3)
def loglower(x):
    k=x.bit_length()-1;v=1<<k
    return k*LOG2LOW+logatanh_lower(S*(x-v)//(x+v))
def piupper(x):
    assert x>60184
    u=loglower(x);a=10*x*S//(10*u-11*S)
    if x>2953652287:a=min(a,x*S*(1000*u*u+1000*S*u+2334*S*S)//(1000*u*u*u))
    return a

def grid(lo,hi,den):
    a=[lo]
    while a[-1]<hi:a.append(min(hi,a[-1]+max(1,a[-1]//den)))
    return a

def run(den):
    qmax=isqrt(H//5001);cmax=H//(5001**2)
    flags=bytearray(b'\1')*(qmax//2+1);flags[0]=0
    for p in range(3,isqrt(qmax)+1,2):
        if flags[p//2]:
            st=p*p//2;flags[st::p]=b'\0'*((len(flags)-1-st)//p+1)
    ends=grid(5000,qmax,den);cends=grid(5000,cmax,den)
    # Below the Dusart formula's cutoff, c grid counts from the short sieve.
    cps=[(1+flags.count(1,1,(x+1)//2)) if x<=60184 else pilower(x) for x in cends]
    counts=[];pis=[];pi=1+flags.count(1,1,2500)
    for l,r in zip(ends,ends[1:]):
        n=flags.count(1,(l+1)//2,(r+1)//2);counts.append(n);pi+=n;pis.append(pi)
    del flags
    total=0;boxes=0;nonzero=0
    for i,(u,na) in enumerate(zip(ends[1:],counts)):
        if u*u*u>=H:break
        for j in range(i,len(counts)):
            w=ends[j+1];nb=counts[j];r=H//(u*w)
            if r<=w:break
            pair=na*nb if i!=j else na*(na-1)//2
            if not pair:continue
            k=bisect_right(cends,r)-1
            count=max(0,cps[k]-pis[j]);boxes+=1
            if count:nonzero+=1
            total+=pair*count
    print('den, qmax, cmax, grid sizes, nonzero boxes',den,qmax,cmax,len(ends),len(cends),nonzero,'of',boxes)
    print('unfiltered triple lower',total,'relative to M',float(F(total,M)))
    truewheel=F(33,128)
    print('ideal wheel lower ratio relative to M',float(total*truewheel/M))
    for label,w in [('3 then first order',F(1,5)),('3,5 then first order',F(39,160)),('3,5,7 then first order',F(49,192))]:
        print(label,'ideal lower ratio vs M',float(total*w/M))
def run_upper(den):
    qmax=isqrt(H//5001);cmax=H//(5001**2)
    flags=bytearray(b'\1')*(qmax//2+1);flags[0]=0
    for p in range(3,isqrt(qmax)+1,2):
        if flags[p//2]:
            st=p*p//2;flags[st::p]=b'\0'*((len(flags)-1-st)//p+1)
    ends=grid(5000,qmax,den);cends=grid(5000,cmax,den)
    cps=[(1+flags.count(1,1,(x+1)//2)) if x<=60184 else piupper(x) for x in cends]
    counts=[];pis=[1+flags.count(1,1,2500)]
    for l,r in zip(ends,ends[1:]):
        n=flags.count(1,(l+1)//2,(r+1)//2);counts.append(n);pis.append(pis[-1]+n)
    del flags
    total=0;boxes=0
    for i,(l,na) in enumerate(zip(ends,counts)):
        if (l+1)**3>H:break
        for j in range(i,len(counts)):
            v=ends[j];nb=counts[j];r=H//((l+1)*(v+1))
            if r<=v:break
            pair=na*nb if i!=j else na*(na-1)//2
            if not pair:continue
            k=bisect_right(cends,r-1)
            assert k<len(cends)
            total+=pair*max(0,cps[k]-pis[j]);boxes+=1
    print('den, boxes',den,boxes)
    print('unfiltered distinct triple upper',total,'relative M',float(F(total,M)))

if __name__=='__main__':
    den=int(argv[1]) if len(argv)>1 else 128
    (run_upper if len(argv)>2 and argv[2]=='upper' else run)(den)
