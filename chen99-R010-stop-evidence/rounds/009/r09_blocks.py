"""Independent verifier for the 15 adjacent finite certificates; packed odd SPF sieve."""
from array import array
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
from runpy import run_path

H=4*10**18
WIDTH=2**24
START=H+WIDTH
TILE=2**16
HERE=Path(__file__).resolve().parent
verify_primes=run_path(str(HERE.parent/'001'/'r09_verify.py'))['verify_prime_table']


def require(ok,why):
    if not ok:
        raise ValueError(why)


def odd_support(maximum):
    # Entry j denotes 2j+1. Descending primes overwrite larger divisors.
    slots=(maximum+1)//2
    root=isqrt(maximum)
    small=[]
    for p in range(3,root+1,2):
        if all(p%q for q in small if q*q<=p):
            small.append(p)
    atom='H' if root<=65535 else 'I'
    spf=array(atom,[0])*slots
    for p in reversed(small):
        start=p*p//2
        count=(slots-1-start)//p+1
        spf[start::p]=array(atom,[p])*count
    packed=bytearray((slots+7)//8)
    # For composite 2j+1 its prime cofactor is detected in the same SPF table.
    for j,p in enumerate(spf):
        if j and (not p or not spf[((2*j+1)//p)//2]):
            packed[j//8] |= 1<<(j%8)
    return packed


def slice_bits(table,first,count):
    # Negative offsets correspond to a prime anchor larger than the target.
    padding=max(0,-first)
    if padding>=count:
        return 0
    first+=padding
    usable=count-padding
    byte,bit=divmod(first,8)
    end=byte+(bit+usable+7)//8
    return (int.from_bytes(table[byte:end],'little')>>bit)<<padding


def endpoint_witness(n,anchors):
    for p in anchors:
        remainder=n-p
        if remainder<3:
            continue
        factors=[]
        for divisor in range(3,isqrt(remainder)+1,2):
            while remainder%divisor==0:
                factors.append(divisor)
                remainder//=divisor
            if len(factors)>2:
                break
        if remainder>1:
            factors.append(remainder)
        if len(factors) in (1,2):
            return p,factors
    raise ValueError(f'no endpoint witness for {n}')


def verify(source=HERE/'lead_blocks.json',start=START,expected_blocks=15,expected_end=H+2**28):
    raw=source.read_bytes()
    cert=json.loads(raw)
    require(cert['start']==start and cert['width']==WIDTH,'wrong endpoints')
    blocks=cert['blocks']
    require(len(blocks)==expected_blocks and all(blocks),'wrong number of blocks')
    anchors={p for block in blocks for p in block}
    require(all(type(p) is int and p>2 and p%2 for p in anchors),'invalid anchor')
    verify_primes(cert['lucas'],anchors)
    maximum=max(start+(i+1)*WIDTH-min(block) for i,block in enumerate(blocks))
    bits=odd_support(maximum)
    total=0
    previous=start
    summary=[]
    endpoints=[]
    for i,block in enumerate(blocks):
        lo=start+i*WIDTH+2
        hi=start+(i+1)*WIDTH
        require(lo==previous+2 and lo<=hi,'gap between blocks')
        missing_count=0
        for left in range(lo,hi+1,2*TILE):
            length=min(TILE,(hi-left)//2+1)
            missing=(1<<length)-1
            for p in block:
                index=(left-p-1)//2
                missing &= ~slice_bits(bits,index,length)
                if not missing:
                    break
            if missing:
                first_missing=left+2*((missing&-missing).bit_length()-1)
                raise ValueError(f'uncovered target {first_missing}')
            missing_count+=missing.bit_count()
            total+=length
        endpoints.extend((endpoint_witness(lo,block),endpoint_witness(hi,block)))
        summary.append((lo,hi,len(block),missing_count))
        previous=hi
    require(previous==expected_end and total==expected_blocks*(WIDTH//2),'incorrect final endpoint or count')
    print('SHA-256',sha256(raw).hexdigest())
    print('unique primes, Lucas nodes, maximum complement',len(anchors),len(cert['lucas']),maximum)
    print('direct endpoint checks',len(endpoints),'first',endpoints[0],'last',endpoints[-1])
    for row in summary:
        print(*row)
    print('total',total,'tiles',total//TILE,'uncovered',sum(row[-1] for row in summary))


if __name__=='__main__':
    verify()
