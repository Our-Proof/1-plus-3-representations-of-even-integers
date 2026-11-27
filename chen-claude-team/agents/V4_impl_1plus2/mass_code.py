import sys, math
sys.dont_write_bytecode=True
sys.path.insert(0, r'e:\code\chen\chen-claude-team\review_1plus2\snapshot')
from fractions import Fraction as Q
from dataclasses import replace
from finite import odd_primes, floor_exp
from ordinary import PrimeGrid, budgets, Sieve
from conversion import triple_mass, survival_upper, missing_factor
primes=odd_primes(floor_exp(Q(19)))
a,b,h=Q('42.83'),Q(43),Q(1,16)
grid=PrimeGrid(primes,h,19)
ordb=next(budgets(primes,a,b,h,(Q('.096'),),(Q('.355'),),Q('.58'),grid,fold_small=47,beta_weight=True,pruned=True,pruned_min_log=Q(10),primitive=True))
fine=replace(ordb.cell,h=h/4,z=ordb.cell.z*4,y=ordb.cell.y*4)
fg=PrimeGrid(primes,h/4,19)
tm=triple_mass(primes,fine,fg,4)
print('zero',tm.zero_medium/1e28,'one-medium/2 sum',sum(tm.one_medium)/2/1e28)
# principal multiplier for theta=.3
cap=int(Q('.3')*a/h); cutoff=min((cap-1)//3,int(cap/3)); print('cap',cap,'cutoff',cutoff)
sv=Sieve(primes,h,cap,cutoff,grid); sv.advance(cutoff)
vr=1
from bounds import I
vr=I(1)
for j in range(ordb.cell.z+1,cutoff+1): vr=(vr*survival_upper(sv.bins[j])).upper()
mf=missing_factor(primes,ordb.cell,cutoff)
print('vol ratio',vr.hi/1e28,'missing',mf.hi/1e28,'gap',sv.gaps[0][cap]/1e28)
