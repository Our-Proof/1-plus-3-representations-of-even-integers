"""Compute reflected trapezoidal mass caps for two cutoffs and seven kernel widths."""
from pathlib import Path
import sys
from r02_weighted_average import A,SIEVE_LIMIT,lower_boxes,prime_list
here=Path(__file__).resolve().parent
if __name__=='__main__':
    ps=prime_list(SIEVE_LIMIT)
    gross={z:v for z,den,v,m in (list(map(int,l.split())) for l in (here/'r02_zmass.tsv').read_text().splitlines())}
    for T in (list(map(int,sys.argv[1:])) or [6,7,8,10,12,14,16,20,25,32,40,60,90]):
        for z in (5000,7000):
            low=0
            for i in range(1,16):
                t=2*(A-2)*i//((T+2)*16)
                if (z*33)**3<=t*32**3:
                    low+=sum(len(ap)*n for ap,n in lower_boxes(t,z,32,ps))
            print(T,z,gross[z]-low//16,flush=True)
