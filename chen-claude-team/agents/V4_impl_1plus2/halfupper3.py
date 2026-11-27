import sys, math, time, pickle
sys.dont_write_bytecode=True
src=open('halfupper2.py').read()
exec(src.split('t0=time.time()')[0])
FT=pickle.load(open('folded_upper_tab.pkl','rb'))
def R3(j,pp,mass,n):
    occ=pp*j; rem=cap-occ
    least=pp*(j-1)*h
    ls=(j-1)*h
    pole=0.6*math.exp(-pp*ls)/(1-math.exp(-ls))
    pbase=max(0,slope*occ*h-1/16+pole)+extra
    qc=coef(occ*h,least)
    degc=slope*h
    deletion=exp_del=0.25*6*b*14*n/Vlo*math.exp(-a)   # removed_prime_fee uses len(block)=14
    best=1e9
    for k in range(rem+1):
        F0,Fd,Fp,Fpd=FT[k]
        e=min(coef((occ+k)*h)*F0, qc*F0+degc*Fd, pbase*Fp+degc*Fpd)
        v=mass*(1+gap0[k])+unit*n*e
        best=min(best,v)
    return best+deletion
t0=time.time()
half=0; sq=0; cnt={'R1':0,'R2':0,'R3':0}
for j in range(zbin+1,ybin+1):
    n=nb.get(j,0)
    if n==0: continue
    rs=[R1(j,1,mb[j],n),R2(j,1,mb[j],n),R3(j,1,mb[j],n)]
    half+=min(rs); cnt['R%d'%(1+rs.index(min(rs)))]+=1
    if j<=cap//2:
        ss=[R1(j,2,m2b[j],n),R2(j,2,m2b[j],n),R3(j,2,m2b[j],n)]
        sq+=min(ss)
print('half-upper (mine, R1+R2+R3) =',half/2,' squares =',sq, cnt)
print('code: half-upper=0.804223513 squares=0.006344166')
