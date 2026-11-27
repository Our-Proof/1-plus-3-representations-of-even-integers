"""Check the consecutive extensions with the independent odd-SPF verifier."""
import argparse
from json import loads
from pathlib import Path
from runpy import run_path

HERE=Path(__file__).resolve().parent
H=4*10**18
before=HERE.parent/'009'

def main(next_blocks,following=False):
    if following:
        old=HERE/'lead_blocks_next.json'
        new=HERE/'lead_blocks_following.json'
        shift=30
    elif next_blocks:
        old=HERE/'lead_blocks.json'
        new=HERE/'lead_blocks_next.json'
        shift=29
    else:
        old=before/'lead_blocks.json'
        new=HERE/'lead_blocks.json'
        shift=28
    prior=loads(old.read_text())
    start=H+2**shift
    assert prior['start']+prior['width']*len(prior['blocks'])==start
    v=run_path(str(before/'r09_blocks.py'))
    v['verify'](new,start,2**(shift-24),H+2**(shift+1))
    if following:
        cert=loads(new.read_text());width=cert['width'];rows=[]
        for i,block in enumerate(cert['blocks']):
            for n in (start+i*width+2,start+(i+1)*width):
                p,f=v['endpoint_witness'](n,block)
                rows.append(f'{n}\t{p}\t'+','.join(map(str,f)))
        assert len(rows)==128
        (HERE/'r09_following_endpoints.tsv').write_text('N\tp\tfactors\n'+'\n'.join(rows)+'\n')

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    group=parser.add_mutually_exclusive_group()
    group.add_argument('--next',action='store_true')
    group.add_argument('--following',action='store_true')
    opts=parser.parse_args()
    main(opts.next,opts.following)
