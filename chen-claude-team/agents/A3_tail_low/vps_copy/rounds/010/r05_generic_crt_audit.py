"""Independent binary quadratic-ring and recursively complete order checks for three targets.
No call into the producer, no probable-prime test, no external factorization.
"""
import json
from pathlib import Path
from math import gcd,isqrt,prod
from hashlib import sha256
from collections import Counter
HERE=Path(__file__).resolve().parent

def mul(a,b,t,n):
    u,v=a;x,y=b
    # X²=tX-1
    return ((u*x-v*y)%n,(u*y+v*x+t*v*y)%n)

def power(t,k,n):
    a=(1,0);b=(0,1)
    while k:
        if k&1:a=mul(a,b,t,n)
        b=mul(b,b,t,n);k//=2
    return a

def norm(a,t,n):
    u,v=a
    return (u*u+t*u*v+v*v)%n

def verify_tree(tree,r):
    seen=set();pending=set();signs=Counter()
    def check(n):
        if n in seen:return
        assert n in tree and n not in pending
        pending.add(n)
        w,fs=tree[n]
        if n==2:assert w==1 and not fs
        else:
            assert n>2 and n%2 and w!=0 and fs and all(2<=f<n for f in fs)
            for f in set(fs):check(f)
            if w>0:
                assert prod(fs)==n-1 and gcd(w,n)==1 and pow(w,n-1,n)==1
                for f in set(fs):assert gcd(pow(w,(n-1)//f,n)-1,n)==1
                signs['integer n-1']+=1
            else:
                t=-w;assert prod(fs)==n+1 and gcd(t*t-4,n)==1
                assert power(t,n+1,n)==(1,0)
                for f in set(fs):
                    a,b=power(t,(n+1)//f,n)
                    assert gcd(norm((a-1,b),t,n),n)==1
                signs['quadratic n+1']+=1
        pending.remove(n);seen.add(n)
    check(r);assert seen==set(tree)
    return len(seen),dict(signs)

def verify(c):
    n,p,q,r=(c[k] for k in ('n','p','q','r'))
    assert n%2==0 and n==p+r*q and all(x>2 and x%2 and x<n for x in (p,q,r))
    assert len({p,q,r})==3
    tree={int(k):v for k,v in c['tree'].items()}
    tsize,signs=verify_tree(tree,r)
    for atom,k,sign,w in [(p,c['i'],c['e'],c['w']),(q,c['j'],c['s'],c['t'])]:
        U=2**k;assert k>1 and (U-1)**2>atom and (atom-sign)%U==0 and sign in (-1,1)
        if sign==1:
            assert gcd(w,atom)==1 and pow(w,(atom-1)//2,atom)==atom-1
        else:
            assert gcd(w*w-4,atom)==1
            assert power(w,(atom+1)//2,atom)==(atom-1,0)
    print('verified',n,'tree nodes',tsize,'branches',signs,'p,q bit lengths',p.bit_length(),q.bit_length(),'r bits',r.bit_length(),flush=True)

# Reconstruct the complete odd P1/P2 anchor catalog directly using independent smallest-factor sieve.
spf=list(range(4097))
for d in range(2,65):
    if spf[d]==d:
        for m in range(d*d,4097,d):
            if spf[m]==m:spf[m]=d
A=[a for a in range(3,4097,2) if spf[a]==a or spf[a//spf[a]]==a//spf[a]]
assert len(A)==1378

def exclusion(n,cap):
    wheel=[d for d in range(2,cap+1) if spf[d]==d];count=Counter()
    for a in A:
        m=n-a;assert m>cap
        p=next((v for v in wheel if m%v==0),None)
        if p is not None:assert 1<p<m and m%p==0;count['small proper divisor']+=1
        else:
            assert pow(2,m-1,m)!=1
            count['Fermat compositeness']+=1
    assert sum(count.values())==1378
    return dict(count)

raw=(HERE/'lead_generic_crt.json').read_bytes();cs=json.loads(raw)
assert len(cs)==2
assert cs[0]['n']==10**105+2**107+10
ref=int((HERE/'r05_anchor_obstruction.txt').read_text().splitlines()[0].split()[1]);assert cs[1]['n']==ref
print('generic SHA256',sha256(raw).hexdigest())
for c in cs:verify(c)
print('prior fixed-anchor obstruction preserved',exclusion(ref,281))
raw=(HERE/'lead_adversarial_target.json').read_bytes();c=json.loads(raw)
print('adversarial SHA256',sha256(raw).hexdigest())
assert 2**315<=c['n']<2**319
verify(c)
assert c['n']%prod(d for d in range(2,230) if spf[d]==d)==ref%prod(d for d in range(2,230) if spf[d]==d)
x=exclusion(c['n'],229);assert x=={'small proper divisor':1256,'Fermat compositeness':122}
print('new fixed-anchor obstruction, preserved with genuine Chen construction',x)
window=HERE/'lead_adversarial_window.json'
if window.is_file():
    center=c['n'];raw=window.read_bytes();ws=json.loads(raw)
    expected=list(range(center-24,center+25,2))
    assert len(expected)==25 and [entry['n'] for entry in ws]==expected
    assert ws[12]==c and 2**315<=expected[0] and expected[-1]<2**319
    print('window SHA256',sha256(raw).hexdigest())
    for entry in ws:verify(entry)
    print('window verified',len(ws),'first',expected[0],'last',expected[-1],'all three factors genuine',flush=True)
