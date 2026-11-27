import sys, pickle
sys.dont_write_bytecode=True
sys.path.insert(0, r'e:\code\chen\chen-claude-team\review_1plus2\snapshot')
from fractions import Fraction as Q
import ordinary, ordinary_inclusion
from finite import odd_primes, floor_exp
from ordinary import PrimeGrid, budgets
captured=[]
orig=ordinary.choose_prefixes
def wrap(primes, limit, mass, ff, lf):
    gap,tree=orig(primes,limit,mass,ff,lf)
    captured.append(dict(primes=tuple(primes),limit=limit,mass=mass,ff=ff,lf=lf,gap=gap,tree=tree))
    return gap,tree
ordinary.choose_prefixes=wrap
primes=odd_primes(floor_exp(Q(19)))
a,b,h=Q('42.83'),Q(43),Q(1,16)
grid=PrimeGrid(primes,h,19)
rs=list(budgets(primes,a,b,h,(Q('.096'),),(Q('.355'),),Q('.58'),grid,fold_small=47,beta_weight=True,
    pruned=True,pruned_min_log=Q(10),primitive=True))
r=rs[0]
print(r.cell, r.volume_lower, r.lower, r.subtraction, r.squares, r.end, r.clearance)
print(len(captured))
pickle.dump(captured,open('trees.pkl','wb'))
