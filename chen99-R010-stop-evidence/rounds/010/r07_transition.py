"""Directed pointwise cost of the R^2/17 transition band, with exact coefficients."""
from collections import defaultdict
from math import gcd, isqrt, prod
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'009'))
from r07_spectral_tail import B, CLASSES, K, M, R, W, ceildiv, weights

UNIT=10**6

def prime_factors(v):
    ans=[]
    i=2
    while i*i<=v:
        if v%i==0:
            ans.append(i)
            v//=i
            assert v%i
        i+=1
    if v>1:
        ans.append(v)
    return tuple(ans)

def divisors(factors):
    parts=[(1,1,1)]
    for p in factors:
        parts+= [(d*p,-mu,ph*(p-1)) for d,mu,ph in parts]
    return parts

def collect(low,high,rows):
    assert R*R//low<=18 and low<=R*R//17<high
    supported={}
    f={d:prime_factors(d) for d,*_ in rows}
    terms=defaultdict(int)
    for i,(d,ld,*_) in enumerate(rows):
        for j in range(i+1):
            e,le=rows[j][:2]
            q=d//gcd(d,e)*e
            v=ld*le*(1+(i!=j))
            if low<=q<=high:
                terms[q]+=17*v
                if q not in supported:
                    supported[q]=tuple(sorted(set(f[d]+f[e])))
            if q%17==0 and low*17<=q<=high*17:
                h=q//17
                terms[h]+=v
                if h not in supported:
                    supported[h]=tuple(sorted(set(f[d]+f[e])- {17}))
    return terms,supported

def sieve_data(rows,limit):
    # Positive terms are accumulated exactly after downward/upward quantisation.
    data=defaultdict(lambda:[0,0])
    for v,_,phi,_,_ in rows:
        if v>limit:
            break
        small=divisors(prime_factors(v))
        mass=UNIT//phi
        expense=ceildiv(UNIT*sum(d for d,_,_ in small),phi)
        for d,mu,ph in small:
            data[d][0]+=mass
            data[d][1]+=expense
    return data

def capacity(h,ds,tables):
    caps=[]
    for table in tables:
        g=sum(mu*table[d][0] for d,mu,_ in ds if d in table)
        c=sum(mu*table[d][1] for d,mu,_ in ds if d in table)
        assert c>=g>0
        caps.append(ceildiv(CLASSES*B*UNIT*g+15*W*h*c*c,W*h*g*g))
    return min(caps)

def cell_cost(fs,sign,cap,mask):
    """Return numerator of optimum times phi(h), for unit classes of mass <=cap."""
    factor_cells=[(1,1)]
    phi=prod(p-1 for p in fs)
    center=sign
    for i,p in enumerate(fs):
        if mask>>i&1:
            factor_cells=[(-v,n*(p-1)) for v,n in factor_cells]
            center*=1-p
        else:
            factor_cells=[(-v,n*(p-2)) for v,n in factor_cells]+[(v*(p-1),n) for v,n in factor_cells]
    if mask==(1<<len(fs))-1:
        assert all(phi*sign*v==center for v,n in factor_cells)
        return 0
    total=0
    available=M
    for v,n in sorted(factor_cells,key=lambda t:sign*t[0],reverse=True):
        value=phi*sign*v-center
        if value<=0 or not available:
            break
        used=min(n*cap,available)
        total+=used*value
        available-=used
    return total

def main(low,high,step,rough=0):
    rows=weights()
    terms,factors=collect(low,high,rows)
    tables=[sieve_data(rows,t) for t in (4000,8000,12000,16000,20000)]
    if rough:
        from r07_rough_cap import parameters,local as rough_cap
        rough_config=parameters(rows)
    bands=defaultdict(lambda:[0,0,0,0,0])
    for h,coef in terms.items():
        if not coef:continue
        fs=factors[h]
        ds=divisors(fs)
        sign=1 if coef>0 else -1
        cap=capacity(h,ds,tables)
        if rough:
            cap=min(cap,rough_cap(h,ds,rough_config))
        phi=ds[-1][2]
        unit=cell_cost(fs,sign,cap,0)
        local=max([unit]+[cell_cost(fs,sign,cap,mask) for mask in range(1,1<<len(fs))])
        den=17*K*K*h*phi
        b=bands[h//step]
        b[0]+=1
        b[1]+=ceildiv(abs(coef)*unit,den)
        b[2]+=ceildiv(abs(coef)*local,den)
        b[3]+=int(local>unit)
        b[4]+=int(sign!=(-1)**len(fs))
    print('from to denominators unit_cost all_mask_cost nonunit_worse sign_changes')
    for block,b in sorted(bands.items()):
        print(max(low,step*block),min(high,step*(block+1)-1),*b)
if __name__=='__main__':
    main(*(map(int,sys.argv[1:] or ('22000000','25000000','100000'))))
