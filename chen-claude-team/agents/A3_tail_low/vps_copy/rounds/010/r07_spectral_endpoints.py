"""Rebuild outer cutoff neighbours by enumerating divisors of each test conductor."""
from math import gcd, isqrt, prod
from r07_transition import R,weights

A=4*10**18
B=401*10**16
S=[q for q in range(17,5001) if all(q%k for k in range(2,isqrt(q)+1))]

def factor(v):
    if gcd(v,30030)>1:return None
    fs=[]
    for p in S:
        if p*p>v:break
        if v%p==0:
            fs.append(p);v//=p
            if v%p==0:return None
    if v>5000:return None
    return tuple(fs+[v]) if v>1 else tuple(fs)

def exact_beta(q,fs,table):
    ds=[1]
    for p in fs:
        ds += [d*p for d in ds if d*p<=R]
    ans=0
    for d in ds:
        for e in ds:
            if d*e//gcd(d,e)==q:ans+=table[d]*table[e]
    return ans

def conductor(h,table):
    fs=factor(h)
    if fs is None:return 0
    v=17*exact_beta(h,fs,table)
    if 17*h<=R**2 and h%17:
        v+=exact_beta(17*h,fs+(17,),table)
    return v

def endpoints(start,step):
    found={}
    n=start
    while len(found)<3:
        if gcd(n,30030)==2:
            f=[p for p in S if n%p==0]
            if not f: found.setdefault('empty',(n,f))
            else:
                found.setdefault('nonunit',(n,f))
                if f[0]>=149:found.setdefault('nonempty_min149',(n,f))
        n+=step
    return found

def neighbours(cut,p,table):
    top=R*max(d for d in table if d%p==0)
    if cut>top:return None,None
    k=(cut-1)//p
    left=k
    while not conductor(p*left,table):left-=1
    right=k+1
    while p*right<=top and not conductor(p*right,table):right+=1
    if p*right>top:return p*left,None
    return p*left,p*right

def collapse(n,h,m):
    fs=factor(h)
    def ram(a,pr):
        return prod(p-1 if a%p==0 else -1 for p in pr)
    def mu(pr):return (-1)**len(pr)
    unit=tuple(p for p in fs if n%p)
    omit=tuple(p for p in fs if n%p==0)
    assert gcd(m,h)==1
    phi=prod(p-1 for p in fs)
    core=prod(p-1 for p in unit)
    # Compare phi(h) times the centered value without rounding.
    a=phi*ram(n-m,fs)-mu(fs)*ram(n,fs)
    b=core*ram(n-m,unit)-mu(unit)*ram(n,unit)
    assert a==mu(omit)*prod(p-1 for p in omit)*b

def main():
    table={d:w for d,w,*_ in weights()}
    edges=[*endpoints(A,2).items(),*endpoints(B,-2).items()]
    print('window endpoints',edges)
    for cut in (R**2//17+1,179000000,200000000,234000000,250000000,300000000):
        for p in (1,43,101,449,1801,2099):
            hl,hr=neighbours(cut,p,table)
            for h in (hl,hr):
                if h is None:continue
                for _,(n,_) in edges:
                    for residue in (1,n,n+1,n-1,3,17*19+1):
                        if gcd(residue,h)==1:collapse(n,h,residue)
                for j in (1,h):
                    collapse(j,h,1)
            print(cut,p,hl,hr)
if __name__=='__main__':main()
