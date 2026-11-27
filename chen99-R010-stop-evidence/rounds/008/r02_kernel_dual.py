"""Add the T=10 singleton constraints for D=1,3 to the multiple-cutoff certificate."""
import csv
import sys
from r02_multi import B,A,DIR,choose,check,divisor,getrows,prime_caps

def assemble(h):
    ds,costs,arows=getrows(h)
    kernels={z:(d,l) for t,y,d,z,l in (map(int,line.split()) for line in (DIR/'r02_kernel.tsv').read_text().splitlines())
             if (t,y)==(10,15) and (d,z) in ((1,5000),(3,7000))}
    caps=[prime_caps(h,max(h+3000,B-B*j//32)) for j in range(32)]
    for line in (DIR/'r02_kernelprefix.tsv').read_text().splitlines():
        t,z,*mass=map(int,line.split())
        assert t==10 and len(mass)==32
        d,l=kernels[z];mask=0 if d==1 else 1
        weights=[f(mask,31^mask) for f in caps]
        assert all(a>=b for a,b in zip(weights,weights[1:]))
        r=(t*100000+z,'mass',d,divisor(31^mask))
        costs[r]=sum(m*(a-b) for m,a,b in zip(mass,weights,weights[1:]+[0]))
        arows[r]={mask:l}
    return ds,costs,arows

def main():
    hs=(B-A,10**12,10**11,10**10,10**9)
    target=DIR/'r02_kernel_certificate.tsv'
    if '--verify' in sys.argv:
        with target.open() as f: rows=list(csv.DictReader(f,delimiter='\t'))
        for h in hs:
            ds,costs,arows=assemble(h);co={}
            for row in rows:
                if int(row['width'])!=h:continue
                t,z,y,n,mult,v=(int(row[k]) for k in ('T','cutoff','yes_or_gcd','no','multiplier','upper_mass'))
                r=(z if t==25 else t*100000+z,row['kind'],y,n)
                assert r not in co and costs[r]==v
                co[r]=mult
            print(h,check(h,ds,costs,arows,co),len(co),flush=True)
        return
    with target.open('w') as f:
        out=csv.writer(f,delimiter='\t',lineterminator='\n')
        out.writerow(('width','T','cutoff','kind','yes_or_gcd','no','multiplier','upper_mass'))
        for h in hs:
            ds,costs,arows=assemble(h);co=choose(h,ds,costs,arows)
            for r,n in sorted(co.items()):
                z,kind,y,no=r
                t,z=divmod(z,100000) if z>=100000 else (25,z)
                out.writerow([h,t,z,kind,y,no,n,costs[r]])
            f.flush()
            print(h,check(h,ds,costs,arows,co),len(co),flush=True)
if __name__=='__main__':main()
