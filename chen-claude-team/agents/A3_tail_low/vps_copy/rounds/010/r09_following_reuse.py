"""Light independent SPF re-use just to the right of the previous 64-block certificate.
No new large prime search; all anchors are from the published Lucas table.
"""
from pathlib import Path
from array import array
from math import isqrt, prod
from json import loads,dumps
from hashlib import sha256
from runpy import run_path
import argparse
HERE=Path(__file__).parent
H=4*10**18;E=H+2**31
WIDTH=2**24

# Descending-prime array overwrite, no whole table bit-packing loop.
def spf_odd(maximum):
    slots=(maximum+1)//2
    ps=[]
    for p in range(3,isqrt(maximum)+1,2):
        if all(p%q for q in ps if q*q<=p):ps.append(p)
    small=array('H',[0])*slots
    for p in reversed(ps):
        i=p*p//2
        small[i::p]=array('H',[p])*((slots-1-i)//p+1)
    return small

def p2(n,spf):
    if n<3 or n%2==0:return False
    p=spf[n//2]
    return not p or not spf[(n//p)//2]

def fact(n):
    f=[]
    for p in range(3,isqrt(n)+1,2):
        while n%p==0:f.append(p);n//=p
        if p*p>n:break
    if n>1:f.append(n)
    return f

def scan(cert,K,patch=False,since=0):
    old=cert['blocks'][-1];prev=cert['blocks'][-2];top=E+2*K
    maximum=top-min(old)
    spf=spf_odd(maximum)
    assert 0<=since<K
    pending=[]
    for l in range(since+1,K+1,1<<16):
        tile=list(range(l,min(K+1,l+(1<<16))))
        for p in old:
            tile=[j for j in tile if not p2(E+2*j-p,spf)]
            if not tile:break
        pending.extend(tile)
    first=pending[0] if pending else K+1
    print('last-block anchors',len(old),'span inspected',since+1,K,'maximum complement',maximum,'missing positions',len(pending),'first miss index',first,'first miss N',E+2*first if pending else None,flush=True)
    if pending:
        n=E+2*first
        f=[(p,fact(n-p)) for p in old]
        assert all(prod(a)==n-p and len(a)>=3 for p,a in f)
        print('first miss exact Ω min',min(len(fs) for p,fs in f),flush=True)
        if first>1:
            last=E+2*(first-1)
            w=next((p,fact(last-p)) for p in old if p2(last-p,spf))
            assert prod(w[1])+w[0]==last and 1<=len(w[1])<=2
            print('last old extension endpoint',last,'witness',w,flush=True)
        if patch:
            candidate=[p for p in prev if top-p<=maximum]
            # If no nearby previous anchor hits, broaden modestly to the full preceding block.
            if not any(p2(n-p,spf) for p in candidate):
                maximum=top-min(old+prev);spf=spf_odd(maximum);candidate=prev
            added=[]
            while pending and len(added)<3:
                current=E+2*pending[0]
                possible=[p for p in candidate if p not in added and p2(current-p,spf)]
                if not possible:break
                # Choose an already certified anchor maximizing the number of remaining points hit.
                p=max(possible,key=lambda p:sum(p2(E+2*j-p,spf) for j in pending))
                added.append(p)
                pending=[j for j in pending if not p2(E+2*j-p,spf)]
                print('patch anchor',p,'first repaired point',current,'remainder factors',fact(current-p),'new first miss',E+2*pending[0] if pending else None,'remaining',len(pending),flush=True)
            finish=E+2*(pending[0]-1 if pending else K)
            if added:
                tab={'support_sha256':sha256((HERE/'lead_blocks_following.json').read_bytes()).hexdigest(),'prior_end':E,'old_anchors':old,'added_anchors':added,'last':finish,'first_missing':E+2*pending[0] if pending else None,'searched_even_positions':K}
                (HERE/'r09_reuse_patch.json').write_text(dumps(tab,separators=(',',':'))+'\n')
                print('patched contiguous extension',finish,'count',(finish-E)//2,flush=True)
    return first

def verify_patch(cert):
    source=HERE/'lead_blocks_following.json'
    record=loads((HERE/'r09_reuse_patch.json').read_text())
    assert record['support_sha256']==sha256(source.read_bytes()).hexdigest()
    old=record['old_anchors'];added=record['added_anchors'];last=record['last'];K=(last-E)//2
    assert old==cert['blocks'][-1] and record['prior_end']==E and last==E+2*K
    assert all(p in {q for block in cert['blocks'][:-1] for q in block} for p in added)
    assert len(set(old+added))==len(old+added)
    spf=spf_odd(last-min(old+added));old_miss=[];new_miss=[]
    for left in range(1,K+1,1<<16):
        tile=list(range(left,min(K+1,left+(1<<16))))
        for p in old:
            tile=[j for j in tile if not p2(E+2*j-p,spf)]
            if not tile:break
        old_miss.extend(tile)
        for p in added:
            tile=[j for j in tile if not p2(E+2*j-p,spf)]
            if not tile:break
        new_miss.extend(tile)
    assert not new_miss
    if 'old_first_missing' in record:
        n=record['old_first_missing'];assert old_miss and n==E+2*old_miss[0]
        factors=record['old_first_miss_factorizations']
        assert [p for p,f in factors]==old
        assert all(prod(f)==n-p and len(f)>=3 and all(fact(q)==[q] for q in f) for p,f in factors)
    print('patch reverified: even points',K,'old misses',old_miss,'new misses',len(new_miss),'last',last)

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--count',type=int,default=1<<18);parser.add_argument('--patch',action='store_true');parser.add_argument('--from-index',type=int,default=0);parser.add_argument('--verify',action='store_true');args=parser.parse_args()
    cert=loads((HERE/'lead_blocks_following.json').read_text())
    assert cert['start']+cert['width']*len(cert['blocks'])==E and cert['width']==WIDTH
    if args.verify:verify_patch(cert)
    else:scan(cert,args.count,args.patch,args.from_index)
