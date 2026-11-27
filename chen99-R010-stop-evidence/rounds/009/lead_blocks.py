"""Cover consecutive translated blocks with one shared prime/semiprime bitmap."""
import argparse
from collections import Counter
import json
from math import gcd
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / '001'))
from r08_verify import allowed_odd_parts, certify_primes, require
from r08_move_patch import probable

START = 4 * 10**18 + 2**24
WIDTH = 2**24
BLOCKS = 15
LOOKBACK = 8192
OUTPUT = HERE / 'lead_blocks.json'


def complementary_bits():
    # Bit j represents 2*j+1. First get one flag per byte, then pack eight flags per byte.
    limit = WIDTH + LOOKBACK
    flags = allowed_odd_parts(limit).to_bytes((limit + 1) // 2, 'little')
    return sum(int.from_bytes(flags[i::8], 'little') << i for i in range(8))


def certificate(anchors):
    nodes = {'2': {}}
    def add(n):
        if str(n) in nodes:
            return
        record = subprocess.check_output(['factor', str(n-1)], text=True)
        factors = sorted(Counter(map(int,record.split(':',1)[1].split())).items())
        for q,_ in factors:
            add(q)
        for w in range(2,n):
            if pow(w,n-1,n)==1 and all(gcd(pow(w,(n-1)//q,n)-1,n)==1 for q,_ in factors):
                nodes[str(n)]={'g':w,'factors':factors}
                return
        raise ValueError(f'no Lucas witness for {n}')
    for p in anchors:
        add(p)
    return nodes


def generate(bits):
    blocks=[]
    whole=(1 << (WIDTH//2))-1
    for j in range(BLOCKS):
        base=START+j*WIDTH
        missing=whole
        anchors=[]
        for d in range(1,LOOKBACK,2):
            p=base-d
            if not probable(p):
                continue
            after=missing & ~(bits >> ((d+1)//2))
            if after != missing:
                anchors.append(p)
                missing=after
            if not missing:
                break
        require(not missing, f'uncovered positions in block {j}')
        blocks.append(anchors)
        print('block', j+1, 'anchors',len(anchors),flush=True)
    nodes=certificate(p for block in blocks for p in block)
    return dict(start=START,width=WIDTH,blocks=blocks,lucas=nodes)


def verify(data,bits):
    require(data['start']==START and data['width']==WIDTH and len(data['blocks'])==BLOCKS,'bounds')
    proved=certify_primes(data['lucas'])
    whole=(1 << (WIDTH//2))-1
    for j,anchors in enumerate(data['blocks']):
        base=START+j*WIDTH
        missing=whole
        for p in anchors:
            require(p in proved and base-LOOKBACK < p < base and p%2==1,'invalid prime anchor')
            missing &= ~(bits >> ((base+1-p)//2))
        require(not missing,f'gap in block {j}')
    print('verified',START+2,START+BLOCKS*WIDTH,BLOCKS*WIDTH//2,
          sum(map(len,data['blocks'])),len(proved),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--generate',action='store_true')
    args=parser.parse_args()
    table=complementary_bits()
    if args.generate:
        data=generate(table)
        verify(data,table)
        tmp=OUTPUT.with_suffix('.tmp')
        tmp.write_text(json.dumps(data,separators=(',',':'))+'\n')
        tmp.replace(OUTPUT)
    verify(json.loads(OUTPUT.read_text()),table)
