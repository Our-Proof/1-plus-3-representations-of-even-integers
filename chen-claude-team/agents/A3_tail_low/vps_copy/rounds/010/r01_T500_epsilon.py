"""Extend the certified all-subinterval Mertens excess down to T=500000."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'005'))
import r01_products as P
from decimal import Decimal as D,ROUND_CEILING
P.T=500000;P.S=750000
T,S,scale,step=P.T,P.S,P.scale,P.step
peak=P.loglog(T);drop=low=0;anchor=-1
for p in P.primes():
    a=T+(p-T)//step*step
    if a!=anchor:c0,c1,c2=P.coefficients(a);anchor=a
    h=p-a
    before=c0+h*(c1+h*c2)-low
    d=p-2;mass=scale//d-(scale+2*d*d-1)//(2*d*d)
    low+=mass;after=before-mass
    peak=max(peak,before);drop=max(drop,peak-after)
ferr=D(step)**3/(6*D(T-step)**3)+D(2*(1+step+step**2))/scale
serr=1/(6*D(T-2)**2)+D(2*S)/scale
local=D(drop)/scale+2*(ferr+serr)+D('1e-17')
# A crossing interval splits at the composite endpoint S exactly; multiply
# the new finite bound by the old all-interval T=750000 bound.
end=P.loglog(S)-low
end_drop=max(0,peak-end)
cross=D(end_drop)/scale+2*(ferr+serr)+D('1e-17')
old=(1+D('.000080385')).ln()
whole=max(local,old,cross+old)
eps=(whole.exp()-1)*10**9
print('local log excess <=',local,'to-end log excess <=',cross,'whole epsilon numerator <',int(eps.to_integral_value(rounding=ROUND_CEILING)),flush=True)
