"""Finite smallest-factor endpoints for the seven cumulative height cuts."""
from functools import lru_cache
from pathlib import Path
import json,sys
from r08_23 import B,Z
import r08_auxcheck as aux
from r08_grid import prime_list

def main():
    ps=prime_list(2_000_000)
    original=aux.dusart_upper
    @lru_cache(None)
    def cached(t): return original(t,ps)
    aux.dusart_upper=lambda t,ps:cached(t)
    for j in range(1,8):
        H=j*B//8+1
        ct=aux.pair_table(ps,H,Z)
        print(json.dumps([H-1,[[t,str(x)] for t,x in sorted(ct.items())]],separators=(',',':')),flush=True)
if __name__=='__main__': main()
