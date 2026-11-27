"""Shared-prime refunds for pre-paid positive pair frequencies, no auxiliary divisors."""
from fractions import Fraction as F
from math import ceil
from collections import defaultdict
from csv import DictReader,writer
from itertools import combinations
from r02_mass_refund import HIT,cap,primes,HERE,UNIT,M

def group(p,rows):
    # rows : (h,leaf,g,err,old)
    G=sum(r[2] for r in rows)
    cross=sum(cap(p*a[1]*b[1]) for a,b in combinations(rows,2))
    fixed=sum(g*(1-F(1,(p-1)*(a-1)))*M+err for h,a,g,err,old in rows)+p*G*cross
    # Use union lower bound on F_p. For each leaf use F_a>=max(F_h,L_a).
    box=F(0)
    for h,a,g,err,old in rows:
        U=cap(h);L=HIT.get(a,0);t=g*h-p*G
        val=lambda v:t*v-g*a*max(v,L)
        box+=max(val(0),val(U),val(min(U,L)))
    before=sum(r[4] for r in rows)
    after=ceil(fixed+box)
    return before-after,before,after

def run(path,cut):
    with open(path) as f:rows=[row for row in DictReader(f,delimiter='\t') if int(row['h'])<=cut]
    stars=defaultdict(list);old=sum(int(row['no_aux_cost']) for row in rows)
    for row in rows:
        h=int(row['h']);fs=primes(h);lo,hi=map(int,(row['gamma_lower_e24'],row['gamma_upper_e24']))
        if len(fs)!=2 or lo<=0:continue
        p,q=fs;g=F(lo+hi,2*UNIT);err=F((hi-lo)*(h+1)*M,2*UNIT)
        for p,a in (fs,fs[::-1]):stars[p].append((h,a,g,err,int(row['no_aux_cost'])))
    print('initial',path.name,cut,len(rows),old,'candidate pair stars',len(stars),flush=True)
    candidates=[]
    for p,rows1 in stars.items():
        if len(rows1)>1:
            for subset in [rows1,*combinations(rows1,2)]:
                refund,before,after=group(p,subset)
                if refund>0:candidates.append((refund,p,tuple(r[0] for r in subset),before,after))
    used=set();chosen=[]
    for refund,p,hs,before,after in sorted(candidates,reverse=True):
        if not used.intersection(hs):
            used.update(hs);chosen.append((refund,p,hs,before,after))
    saving=sum(r[0] for r in chosen)
    print('complete band saving',saving,'joint upper',old-saving,'groups',len(chosen),'frequencies',len(used),flush=True)
    return chosen
if __name__=='__main__':
    with (HERE/'r02_small_star.tsv').open('w') as f:
        w=writer(f,delimiter='\t',lineterminator='\n');w.writerow(('refund','pivot','frequencies','before','after'))
        for a,b,c in [(100001,112000,102500),(1000001,1100000,1010000)]:
            for refund,p,hs,before,after in run(HERE/f'r02_refined_{a}_{b}.tsv',c):w.writerow((refund,p,','.join(map(str,hs)),before,after))
