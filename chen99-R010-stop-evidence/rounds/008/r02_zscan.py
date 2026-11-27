"""Sweep alternate cutoffs with certified tapered bad mass and a fixed 32-mode lower sieve."""
from pathlib import Path
from r02_weighted_average import A,B,CUT,lower_boxes,prime_list,tail,SIEVE_LIMIT
import sys

def total_mass(z,den,ps):
    assert z**6>B
    upper=sum(tail(ps,z,k,[B],den)[0] for k in (3,4,5))
    lower=0
    for i in range(1,16):
        t=2*(A-2)*i//(27*16)
        if(z*33)**3>t*32**3:continue
        lower+=sum(len(ap)*n for ap,n in lower_boxes(t,z,32,ps))
    return upper,upper-lower//16

if __name__=='__main__':
    den=int(sys.argv[1])
    ps=prime_list(SIEVE_LIMIT)
    for z in map(int,sys.argv[2:]):print(z,den,*total_mass(z,den,ps),flush=True)
