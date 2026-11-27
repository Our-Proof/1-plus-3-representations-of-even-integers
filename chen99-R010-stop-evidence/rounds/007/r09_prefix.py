"""Independent Lucas and prime-power valuation replay for the new closed interval."""
import hashlib
import json
from math import isqrt
from pathlib import Path
import runpy

here=Path(__file__).resolve().parent
old=here.parent/'001'
lib=runpy.run_path(str(old/'r09_verify.py'))
require=lib['require']

def main():
    rawold=(old/'r08-certificate.json').read_bytes()
    rawnew=(here/'lead_prefix.json').read_bytes()
    earlier=json.loads(rawold)
    added=json.loads(rawnew)
    base=4*10**18
    require(earlier['base']==base,'wrong origin')
    require(set(earlier['lucas']).isdisjoint(added['lucas']),'colliding node')
    combined=earlier['lucas']|added['lucas']
    oldanchors=earlier['anchors']
    newanchors=added['anchors']
    anchors=oldanchors+newanchors
    lib['verify_prime_table'](combined,anchors)
    for p in anchors:require(2<p<base,'bad anchor')
    require(len(set(anchors))==len(anchors),'duplicated anchor')
    low,high=3_400_686,1<<23
    counts=lib['prime_factor_counts'](base+high-min(anchors))
    require([counts[k] for k in (1,2,9,27,45)]==[0,1,2,3,3],'bad repeated factors')
    holes=[]
    failed_old=[]
    witness_types=[0,0,0]
    for k in range(low,high+1,2):
        n=base+k
        for i,p in enumerate(anchors):
            omega=counts[n-p]
            if omega in (1,2):
                witness_types[omega]+=1
                if i>=len(oldanchors):
                    failed_old.append((k,base-p,n-p,omega))
                break
        else:
            holes.append(k)
    require(not holes,'missing '+str(holes))
    require(sum(witness_types)==(high-low)//2+1,'bad endpoint')
    # Independently check each added-anchor rescue, with explicit small factors.
    def decompose(m):
        fs=[]
        for d in range(2,1+isqrt(m)):
            while m%d==0:
                fs.append(d);m//=d
        if m>1:fs.append(m)
        return fs
    print('old, new, merged nodes',len(earlier['lucas']),len(added['lucas']),len(combined))
    print('sha256 data',*[hashlib.sha256(i).hexdigest() for i in (rawold,rawnew)])
    print('new first, last, count, uncovered',base+low,base+high,sum(witness_types),len(holes))
    print('anchored complements prime, semiprime',*witness_types[1:])
    for k,gap,c,w in failed_old:
        factors=decompose(c)
        require(len(factors)==w,'incorrect factor count')
        print('old miss: offset, anchor displacement, complement, factors',k,gap,c,factors)
    print('cumulative added since published',high//2,'next even',base+high+2)
if __name__=='__main__':main()
