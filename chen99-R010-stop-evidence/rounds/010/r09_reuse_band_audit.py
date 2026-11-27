"""Independent segmented minimum-factor check on the newly translated two-bank band.
The old last-bank omissions are independently factored and repaired using the
preceding published bank; no new large prime search and no frozen patch edits.
"""
from array import array
from pathlib import Path
from math import isqrt,prod
from hashlib import sha256
from json import loads,dumps
from runpy import run_path
HERE=Path(__file__).parent
H=4*10**18;E=H+2**31
FIRST=8388609;STOP=41943040;STEP=1<<20
SOURCE=HERE/'lead_blocks_following.json'
HASH='d245f8d6a54424b4f72e64b8b89e102228ef5989d151b2ee3b2c0a48da84a2b8'

def prime_flags(maximum):
    # Position i is odd 2i+1; one deliberately excluded.
    n=(maximum+1)//2;a=bytearray(b'\1')*n;a[0]=0
    for p in range(3,isqrt(maximum)+1,2):
        if a[p//2]:
            i=p*p//2;a[i::p]=bytes((n-1-i)//p+1)
    return a

def min_factor(a,b,primes):
    assert a%2==b%2==1 and a<=b
    n=(b-a)//2+1;spf=array('H',[0])*n
    for p in reversed(primes):
        if p*p>b:continue
        m=max(p*p,((a+p-1)//p)*p)
        if not m%2:m+=p
        if m<=b:
            i=(m-a)//2;spf[i::p]=array('H',[p])*((n-1-i)//p+1)
    return spf

def factor(n,primes):
    orig=n;f=[]
    for p in primes:
        if p*p>n:break
        while n%p==0:f.append(p);n//=p
    if n>1:f.append(n)
    assert prod(f)==orig
    return f

def scan():
    raw=SOURCE.read_bytes();assert sha256(raw).hexdigest()==HASH
    c=loads(raw);assert c['start']+c['width']*len(c['blocks'])==E
    old=c['blocks'][-1];prev=c['blocks'][-2]
    # The entire source table was checked in r09_blocks, and replay it again.
    v=run_path(str(HERE.parent/'009'/'r09_blocks.py'))
    v['verify_primes'](c['lucas'],set(old+prev))
    maximum=E+2*STOP-min(old+prev)
    pf=prime_flags(maximum//3);primes=[p for p in range(3,isqrt(maximum)+1,2) if pf[p//2]]
    omissions=[];total=0
    # Both endpoint witnesses independently checked by ordinary trial division.
    endpoints=[]
    for n in (E+2*FIRST,E+2*STOP):
        for p in old+prev:
            f=factor(n-p,primes)
            if len(f) in (1,2):endpoints.append((n,p,f));break
        else:raise ValueError(('endpoint miss',n))
    for first in range(FIRST,STOP+1,STEP):
        last=min(STOP,first+STEP-1);count=last-first+1;lo=E+2*first-max(old);hi=E+2*last-min(old)
        sf=min_factor(lo,hi,primes)
        live=list(range(count))
        for p in old:
            off=(max(old)-p)//2
            # All odd complements in this slice are >1; zero SPF means prime.
            rem=[]
            for j in live:
                k=j+off;s=sf[k]
                if s and not pf[((lo+2*k)//s)//2]:rem.append(j)
            live=rem
            if not live:break
        for j in live:
            n=E+2*(first+j)
            factors=[factor(n-p,primes) for p in old]
            assert all(len(f)>=3 for f in factors)
            for p in prev:
                f=factor(n-p,primes)
                if len(f) in (1,2):omissions.append((n,p,f));break
            else:raise ValueError(('uncovered target',n))
        total+=count
        print('tile',first,last,'primary omissions',len(live),'cumulative',len(omissions),flush=True)
    assert total==STOP-FIRST+1
    out={'source_sha256':HASH,'first_index':FIRST,'last_index':STOP,'first_target':E+2*FIRST,'last_target':E+2*STOP,'count':total,'primary_miss_count':len(omissions),'repair_witnesses':omissions,'endpoint_witnesses':endpoints,'uncovered':0}
    (HERE/'r09_reuse_band_audit.json').write_text(dumps(out,separators=(',',':'))+'\n')
    print('complete',total,'first/last',out['first_target'],out['last_target'],'repaired',len(omissions),'uncovered',0,'endpoints',endpoints,flush=True)

if __name__=='__main__':scan()
