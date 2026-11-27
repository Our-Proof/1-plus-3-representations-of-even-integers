"""Re-normalize true T80 weighted witnesses and use an upper cap on high-weight atoms."""
from fractions import Fraction as Q
from math import ceil
from r02_rv_audit import ld
A=4*10**18-2; B=401*10**16-2; T=80; q=Q(T,T+2)
L=4755384658808120;den=Q('42.84');void=4756962282036834
assert ld(A*q)[0]>Q(2,T) and ld(A*q)[0]>1
round_up=lambda x: Q(-(-x.numerator*10**6//x.denominator),10**6)
d0=round_up(ld(A*q)[1])
base=L*den/d0;print('max weighted log cap',d0,'renormalized floor',base.numerator//base.denominator,'over void ceiling',base.numerator//base.denominator-void)
# True rough witness p is coprime W and avoids N mod every W factor, so 1485
# reduced classes mod W (ordinary N). Use BT on high-weight short interval.
W=15015;phi=5760;classes=1485
best=(Q(0),None);best_multi=(Q(0),None);prev=d0;cum=Q(0);rows=[]
for i in range(1,101):
    delta=Q(i,1000)
    e= -ld((1-delta)*q)[0]/ld(A)[0]
    eps=Q(-(-e.numerator*10**6//e.denominator),10**6)
    dl=round_up(ld((1-delta)*q*A)[1]) # outside band log-weight cap, scaled A/X
    assert d0>dl
    # Since eps*log X >= -log((1-delta)q), for v>=x+eps*(X-x),
    # g(v) log v <=(1-eps)log X <=log((1-delta)q X).
    Y=B*(delta*q+eps*(1-q))
    z=ld(Y/W)[0];assert z>1
    U=ceil(Q(2*classes,phi)*Y/z)
    # If w_i weighted sum >=L, s true prime count, s_hi<=U, then
    # L*den <=dl*s+(d0-dl)*s_hi <=dl*s+(d0-dl)*U.
    score=(L*den-(d0-dl)*U)/dl
    if score>best[0]:best=(score,(delta,eps,dl,U))
    assert dl<prev
    cum+=(prev-dl)*U;prev=dl;rows.append((delta,eps,dl,U))
    multi=(L*den-cum)/dl
    if multi>best_multi[0]:best_multi=(multi,(delta,eps,dl,U,cum))
value,detail=best;out=value.numerator//value.denominator
print('best high-band cap delta, taper epsilon, outside log cap, BT population',detail)
print('new count lower floor',out,'gain vs L',out-L,'over ideal pair void',out-void)
assert out>base
multi,details=best_multi;ml=multi.numerator//multi.denominator
print("multilevel cap",details)
print("multilevel count lower floor",ml,"gain vs L",ml-L,"over ideal pair void",ml-void)
assert ml>out
from pathlib import Path
Path(__file__).with_name("r02_t80_renorm.tsv").write_text("delta\tepsilon\tlog_cap\tBT_population\n"+"".join("\t".join(map(str,r))+"\n" for r in rows))
