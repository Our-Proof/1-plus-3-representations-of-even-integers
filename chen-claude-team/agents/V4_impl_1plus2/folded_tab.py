import sys, math, time, pickle
sys.dont_write_bytecode=True
exec(open('lower_indep.py').read().split('def coef')[0])
def tab(K,side):
    acc=accepted(K,side)
    bm=sum(1<<i for i in block)
    A={}
    for m,s in acc:
        v=m&~bm; c=m&bm
        ph=phi_of(c,block)
        sub=c
        while True:
            A[(v,sub)]=A.get((v,sub),0)+Q(s,ph)
            if sub==0:break
            sub=(sub-1)&c
    out=[Q(0)]*4
    for (v,u),val in A.items():
        pu=phi_of(u,block)
        ps=1
        for i in block:
            if u>>i&1: ps*=primes[i]-2
        deg=sum(cost[i] for i in range(n) if (v|u)>>i&1)
        av=abs(val)
        out[0]+=pu*av; out[1]+=pu*av*deg; out[2]+=ps*av; out[3]+=ps*av*deg
    return [float(x) for x in out]
if __name__=='__main__':
    t=time.time()
    r=tab(300,0); print(r,time.time()-t)
    ks=list(range(0,332,int(sys.argv[1]) if len(sys.argv)>1 else 3))
    res={}
    for K in ks:
        res[K]=tab(K,0)
        if K%30==0: print(K,res[K],time.time()-t,flush=True)
    pickle.dump(res,open('folded_upper_tab.pkl','wb'))
