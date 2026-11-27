"""Replay the next sixteen adjacent finite blocks with the original Lucas verifier."""
import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / '009'))
import lead_blocks as previous

def main(build):
    previous.START = 4*10**18 + 2**28
    previous.BLOCKS = 16
    path = HERE / 'lead_blocks.json'
    bits = previous.complementary_bits()
    if build:
        data = previous.generate(bits)
        previous.verify(data,bits)
        tmp = path.with_suffix('.tmp')
        tmp.write_text(json.dumps(data,separators=(',',':'))+'\n')
        tmp.replace(path)
    previous.verify(json.loads(path.read_text()),bits)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--generate',action='store_true')
    main(parser.parse_args().generate)
