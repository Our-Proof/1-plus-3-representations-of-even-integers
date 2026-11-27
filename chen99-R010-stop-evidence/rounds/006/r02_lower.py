"""Buchstab lower certificates for a specified set of guaranteed small divisors."""
from contextlib import redirect_stdout
from io import StringIO
from math import prod
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1] / '005'))
from r05_mod3 import certify

Q=(3,5,7,11,13)
if __name__=='__main__':
    for D in map(int,sys.argv[1:]):
        skipped={q for q in Q if D%q==0}
        anchor=1 if 3 in skipped else 3
        out=StringIO()
        with redirect_stdout(out):
            certify(skipped,anchor,[30000],full=True)
        print(D,out.getvalue().split()[-1],flush=True)
