import sys, math, time, pickle
sys.dont_write_bytecode=True
exec(open('halfupper_indep.py').read().split('# brute Rosser upper')[0])
gap0,cnt0=pickle.load(open('rosser_upper_tab.pkl','rb'))
from ordinary_inclusion import choose_prefixes, prefix_conductor_moments
SC=10**28
pruned=tuple(spr)
slope=50/193
def R1(j,pp,mass,n):
    occ=pp*j; rem=cap-occ
    best=1e9
    for k in range(rem+1):
        v=mass*(1+gap0[k])+unit*coef((k+occ)*h)*n*cnt0[k]
        best=min(best,v)
    return best
def R2(j,pp,mass,n):
    occ=pp*j; rem=cap-occ
    if occ*h<10: return 1e9
    least=pp*(j-1)*h
    base=coef(occ*h,least)   # beta_zero_bound(largest, least)+extra
    ls=(j-1)*h
    pole=0.6*math.exp(-pp*ls)/(1-math.exp(-ls))
    pbase=max(0,slope*occ*h-1/16+pole)+extra
    level=int(math.exp(min(rem*h,13.0)))
    best=1e9
    for div in (1,2,4,8):
        ff=int(unit*n*base/div*SC); lf=int(unit*n*slope/div*SC)
        gap,tree=choose_prefixes(pruned,level,int(mass*SC),ff,lf)
        mo=prefix_conductor_moments(pruned,tree)
        gap/=SC
        sm=mo.absolute/SC; lm=mo.log_absolute/SC
        rl=min(rem*h,mo.log_level/SC)
        deletion=0.25*6*b*15*n/Vlo*math.exp(-a)
        tot=coef(occ*h+rl)
        f1=unit*n*min(tot*sm, base*sm+slope*lm)+deletion
        pm=mo.primitive/SC; lpm=mo.log_primitive/SC
        f2=unit*n*(pbase*pm+slope*lpm)+deletion
        best=min(best,mass*(1+gap)+min(f1,f2))
    return best
t0=time.time()
half=0; sq=0; used={}
for j in range(zbin+1,ybin+1):
    n=nb.get(j,0)
    if n==0: continue
    r1=R1(j,1,mb[j],n); r2=R2(j,1,mb[j],n)
    half+=min(r1,r2)
    if j<=cap//2:
        s1=R1(j,2,m2b[j],n); s2=R2(j,2,m2b[j],n); sq+=min(s1,s2)
    if j%20==0: print(j,r1,r2,time.time()-t0,flush=True)
print('half-upper (mine, R1+R2 only) =',half/2,' squares =',sq)
print('code: half-upper=0.804223513 squares=0.006344166')
