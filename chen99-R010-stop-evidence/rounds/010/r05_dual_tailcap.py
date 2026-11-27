"""Uniform lcm-range version of the already-established 02/07 true CRT unit caps."""
from fractions import Fraction as F
from math import ceil
from r07_joint_audit import B,M,W,CLASSES,DEPTH,CFGS
# Worst-case loss over at most six auxiliary primes, for every existing inner sieve row.
rows=[]
for row in DEPTH:
    g=row['G_lo']-sum(sorted(row['G_remove_hi'].values(),reverse=True)[:6])
    if g<=0:continue
    c=row['C_hi'];scale=row['scale']
    rows.append((F(CLASSES*scale,W*g),F(15*c*c,g*g)))

def cap_ratio(qmax):
    # A ratio k such that cap(q) <= k B/q for all 1<=q<=qmax.
    e=F(qmax,B)
    plain=min(F(CLASSES,W)+CLASSES*e,*(a+(ceil(err)+1)*e for a,err in rows))
    best=plain
    for cfg in CFGS:
        J,Q=cfg['J'],cfg['Q']
        cap=F(cfg['recips'],Q)+(cfg['repeats']+1)*e
        for mass,count in cfg['bins'].values():
            cap+=min(plain*count,*(a*F(mass,Q)+(ceil(err*count)+1)*e for a,err in rows))
        best=min(best,(cap/J)+e)
    return best
for q in (10**6,10**7,3*10**7,10**8,4*10**8):
    c=cap_ratio(q); print('q<=',q,'cap coefficient <',float(c),'normalized to M',float(c*B/M))
