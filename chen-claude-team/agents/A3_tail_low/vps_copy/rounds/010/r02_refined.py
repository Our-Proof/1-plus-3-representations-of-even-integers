"""Apply simultaneous true prime marginals and the Omega>=3 progression cap."""
from pathlib import Path
from functools import cache
from csv import DictReader,writer
import json
import sys
import r02_band as base
from r02_band import ceildiv,HERE,B,W,CLASSES
from r02_energy_sum import integrate

def read_marginals():
    data=dict(base.HIT)
    for file in sorted(HERE.glob('r02_marginal_*.tsv')):
        p=int(file.stem.split('_')[-1])
        rows=[tuple(map(int,s.split())) for s in file.read_text().splitlines()]
        assert rows[0][0]==5000 and rows[-1][1]==159936019194
        assert all(x[1]==y[0] for x,y in zip(rows,rows[1:]))
        data[p]=integrate(rows)
    if (HERE/'r02_tune31_8.tsv').exists():
        paths=[HERE/'r02_marginal_31.tsv',*sorted(HERE.glob('r02_tune31_*.tsv'))]
        tables=[[tuple(map(int,s.split())) for s in p.read_text().splitlines()] for p in paths]
        assert len(set(map(len,tables)))==1
        combined=[]
        for group in zip(*tables):
            assert len({r[:2] for r in group})==1
            combined.append((*group[0][:2],max(r[2] for r in group),max(r[3] for r in group),max(r[4] for r in group)))
        data[31]=integrate(combined)
    return data

@cache
def sieve_options(t):
    opts=[]
    ps=base.primes(t)
    for row in base.INNER:
        g=row['G_lo']-sum(row['G_remove_hi'][str(p)] for p in ps)
        c=row['C_hi']-max((row['C_remove_lo'][str(p)] for p in ps),default=0)
        if g>0:
            u=row['scale']
            opts.append((CLASSES*B*u/(W*t*g),15*(c/g)**2,u,g,c))
    return opts

def local(t,config,ordinary):
    j,q=config['J'],config['Q']
    opts=sieve_options(t)
    cost=ceildiv(B*config['recips'],t*q)+config['repeats']
    for mass,n in config['bins'].values():
        # Floats choose an admissible D. All claimed upper bounds use integer arithmetic.
        avg=mass/(q*n)
        _,_,u,g,c=min(opts,key=lambda d:d[0]*avg+d[1])
        cost+=ceildiv(CLASSES*B*u*mass,W*t*g*q)+ceildiv(15*c*c*n,g*g)
    return min(ordinary(t),ceildiv(cost,j))
def main():
    base.HIT.update(read_marginals())
    print('checked marginals',base.HIT,flush=True)
    confs=[json.loads(p.read_text()) for p in sorted(HERE.glob('r02_factor_cap*.json'))]
    direct=base.cap
    base.cap=cache(lambda t:min(local(t,c,direct) for c in confs))
    for arg in sys.argv[1:]:
        file=Path(arg)
        target=file.with_name(file.name.replace('band_','refined_'))
        tmp=target.with_suffix('.partial')
        with file.open() as f,tmp.open('w') as o:
            it=DictReader(f,delimiter='\t');out=writer(o,delimiter='\t',lineterminator='\n')
            out.writerow(it.fieldnames)
            for v in it:
                h=int(v['h']);lo=int(v['gamma_lower_e24']);hi=int(v['gamma_upper_e24'])
                one=all_masks=0
                for sig,n in ((1,max(0,hi)),(-1,max(0,-lo))):
                    if n:
                        c1,ca=base.signed(h,sig)
                        one=max(one,ceildiv(n*c1,base.UNIT))
                        all_masks=max(all_masks,ceildiv(n*ca,base.UNIT))
                assert one<=int(v['no_aux_cost']) and all_masks<=int(v['all_masks_cost'])
                out.writerow((h,lo,hi,one,all_masks))
        tmp.replace(target)
        print(target.name,flush=True)
if __name__=='__main__':main()
