"""Joint population coefficient settlement on already-enumerated support."""
from fractions import Fraction as F
from math import ceil,prod
from collections import defaultdict
from csv import DictReader
from pathlib import Path
from r02_band import HERE,M,UNIT,primes,divs
from r02_joint import cap
from r02_refined import read_marginals
HIT=read_marginals();mlo=max((p-1)*u for p,u in HIT.items())

def run(path,cut):
    with open(path) as f:rows=[row for row in DictReader(f,delimiter='\t') if int(row['h'])<=cut]
    G=F(0);nonmass=F(0);err=F(0); sep=F(0);allco=defaultdict(F);trco=defaultdict(F)
    for row in rows:
        h=int(row['h']);fs=primes(h);k=len(fs);ph=prod(p-1 for p in fs)
        lo,hi=map(int,(row['gamma_lower_e24'],row['gamma_upper_e24']));g=F(lo+hi,2*UNIT)
        err+=F(hi-lo,2*UNIT)*(h+1)*M
        gc=g*((-1)**k-F(1,ph));G+=gc
        coeff={t:g*t*(-1)**len(primes(h//t)) for t in divs(h) if t!=1}
        for t,v in coeff.items():allco[t]+=v
        value=sum(v*(cap(t) if v>0 else HIT.get(t,0)) for t,v in coeff.items())
        if k==2 and g>0:
            a,b=fs;u=cap(h)
            value=min(value,g*(h*u-a*max(HIT.get(a,0),u)-b*max(HIT.get(b,0),u)))
            # Keep the F_p - F_h terms with positive known lower bounds, or fold into F_h.
            for p in (a,b):
                if HIT.get(p,0)<u:coeff[p]=0;coeff[h]-=g*p
        nonmass+=value
        sep+=value+gc*(M if gc>0 else mlo)
        for t,v in coeff.items():trco[t]+=v
    mass=G*(M if G>0 else mlo)
    naive=sum(v*(cap(t) if v>0 else HIT.get(t,0)) for t,v in allco.items())+mass+err
    transformed=sum(v*(cap(t) if v>0 else HIT.get(t,0)) for t,v in trco.items())+mass+err
    baseline=sum(int(row['no_aux_cost']) for row in rows)
    group=nonmass+mass+err
    opt=ceil(min(group,naive,transformed))
    print('band',Path(path).name,'cut',cut,'n',len(rows),'masscoef sign',G>0,'original',baseline,'reproduction',ceil(sep+err),'mass-only',ceil(group),'allco',ceil(naive),'transformed',ceil(transformed),'refund',baseline-opt,flush=True)
    return opt
if __name__=='__main__':
    for a,b,c in [(5001,6500,5075),(100001,112000,102500),(1000001,1100000,1010000)]:
        run(HERE/f'r02_refined_{a}_{b}.tsv',c)
