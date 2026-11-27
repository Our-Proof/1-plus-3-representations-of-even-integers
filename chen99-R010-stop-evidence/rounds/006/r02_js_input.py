"""Emit verified thousandth-log weights for the independent scaled integer replay."""
from decimal import Decimal, localcontext
import json
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1] / '005'))
from r05_mod3 import prime_list, weights

if __name__=='__main__':
    with localcontext() as ctx:
        ctx.prec=60
        assert Decimal(401*10**16).ln().next_minus()*1000>42835
    print(json.dumps([[p,*weights(p)] for p in prime_list(30000)],separators=(',',':')))
