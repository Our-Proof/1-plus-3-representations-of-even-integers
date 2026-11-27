from mpmath import mp, mpf, mpc, dirichlet, findroot, log, pi, fabs
mp.dps=15
def zeros(chi,T=60,step=mpf('0.1')):
    mod=len(chi); out=[]
    f=lambda t: dirichlet(mpc(0.5,t),chi)
    ts=[step*k for k in range(1,int(T/step))]
    vals=[abs(f(t)) for t in ts]
    for i in range(1,len(ts)-1):
        if vals[i]<vals[i-1] and vals[i]<vals[i+1] and vals[i]<0.6:
            try:
                r=findroot(lambda s: dirichlet(s,chi), mpc(0.5,ts[i]))
                if abs(r.real-0.5)<1e-6 and r.imag>0 and all(abs(r.imag-z)>1e-4 for z in out): out.append(r.imag)
            except Exception: pass
    return sorted(out)
for name,chi,D in (('chi_-3',[0,1,-1],3),('chi_-4',[0,1,0,-1],4),('chi_5',[0,1,-1,-1,1],5)):
    z=zeros(chi,45)
    B=sum(2/abs((mpc(0.5,g)+1)*(mpc(0.5,g)+2)) for g in z)  # +-gamma (real chars)
    T=45
    tail=(1/pi)*(log(D*T/(2*pi))+1)/T
    bound=mpf(50)/193*log(D)-mpf(1)/16
    print(name,'zeros up to 45:',len(z),[float(x) for x in z[:4]],'B_trunc',float(B),'tail est',float(tail),'bound (30)',float(bound))
