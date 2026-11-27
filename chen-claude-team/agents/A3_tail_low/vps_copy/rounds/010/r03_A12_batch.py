"""A real two-prime extension block: exact primitive pair and signed same-c batch.
Every result uniform in ordinary N and all auxiliary-unit N.
"""
from array import array
from fractions import Fraction as F
from math import prod,gcd
from r03_A12_centered import (A,B,K,X,W,low_pairs,pi_ap_bounds,ceilq,floorq,
    WPS,DIMS,PH,STEPS,WI,complement,total_upper,signed_min,pop_bounds)
from r03_A12_projected import COORDS
from r03_directional import P

S=10**9
H=sum(F(1,p-1) for p in P if 17<=p<=5000)
BLOCK=(29,31)

def masks(h,single=False):
    TS=((3,5,7,11),(3,5,7,13),(3,5,11,13)) if single else ((),(3,5),(3,5,7),(3,7))
    out=[]
    for T in TS:
        t=prod(T)
        if h*t>100000:continue
        ids=[WPS.index(p) for p in T]
        nd=[DIMS[i] for i in ids];strides=[prod(nd[:k]) for k in range(len(ids))]
        v=[sum(row[i]*s for i,s in zip(ids,strides)) for row in COORDS]
        assert len(set(v))==prod(nd)
        out.append((T,t,prod(nd),v))
    return out

def project_max(row,mp,n):
    if n==1:return [max(row)]
    lo=min(row);out=[lo]*n
    for i,w in zip(mp,row):
        if w>out[i]:out[i]=w
    return out

def lp_upper(al,ps,proj,den):
    h=prod(ps);T,t,n,v=proj
    assert len(al)==prod(p-1 for p in ps)*n
    lo,hi,L,_=pi_ap_bounds(h*t,ps+T)
    return F(-signed_min([-w for w in al],lo,hi,L,total_upper()),den)

def histograms(vals,ws,p,q):
    h=p*q
    ip=[-1]*p;iq=[-1]*q;ih=[-1]*h
    for j in range(1,p):ip[j]=j-1
    for j in range(1,q):iq[j]=j-1
    units=[u for u in range(1,h) if gcd(u,h)==1]
    for j,u in enumerate(units):ih[u]=j
    rp=array('I',[0])*((p-1)*PH);rq=array('I',[0])*((q-1)*PH)
    rh=array('I',[0])*(len(units)*PH);r0=[0]*PH
    for m,w in zip(vals,ws):
        v=WI[w];i=ip[m%p];j=iq[m%q];k=ih[m%h]
        assert min(v,i,j,k)>=0
        r0[v]+=1;rp[i*PH+v]+=1;rq[j*PH+v]+=1;rh[k*PH+v]+=1
    assert sum(rp)==sum(rq)==sum(rh)==sum(r0)==len(vals)
    return r0,rp,rq,rh,units

def main():
    import sys
    p,q=tuple(map(int,sys.argv[1:])) if len(sys.argv)>1 else BLOCK
    h=p*q;fp=p-1;fq=q-1;f=fp*fq
    vals,ws=low_pairs()
    r0,rp,rq,rh,units=histograms(vals,ws,p,q)
    g0=complement(r0);Mlo,Mhi=pop_bounds(g0,W,WPS)
    print('p,q, M_R',p,q,Mlo,Mhi,flush=True)
    dp=[];dq=[];scost=[]
    for ps,raw,fd,store in ((p,rp,fp,dp),(q,rq,fq,dq)):
        proj=masks(ps,True);acc=[[] for _ in proj]
        for i in range(fd):
            row=complement(raw[i*PH:(i+1)*PH])
            d=[fd*x-y for x,y in zip(row,g0)]
            store.append(d)
            for a,pr in zip(acc,proj):
                _,_,n,v=pr
                a.extend(project_max([-x for x in d],v,n))
        assert all(sum(row[j] for row in store)==0 for j in range(PH))
        vv=[(lp_upper(a,(ps,),pr,fd),pr[0]) for a,pr in zip(acc,proj)]
        z,t=min(vv);cost=z*(2-H+F(1,fd));scost.append((z,cost))
        print('single',ps,'deficit',ceilq(z),'T',t,'primitive global scaled cost',ceilq(cost),flush=True)
    # Use exact directed coefficient per arithmetic sign in the joint batch.
    ap=2-H+F(1,fp);aq=2-H+F(1,fq)
    apl,apu=floorq(S*ap),ceilq(S*ap);aql,aqu=floorq(S*aq),ceilq(S*aq)
    assert 0<apl<=apu and 0<aql<=aqu
    # Pair primitive integer d_pq = f*Fpq-fp*Fp-fq*Fq+g, per c, after wheel.
    proj=masks(h);aa=[[[] for _ in proj] for _ in range(3)]
    for i,u in enumerate(units):
        row=complement(rh[i*PH:(i+1)*PH])
        d0=[f*x-y for x,y in zip(row,g0)]
        a=dp[u%p-1];b=dq[u%q-1]
        d2=[z-x-y for z,x,y in zip(d0,a,b)]
        # Upper directed rounding; the exact weight numerator / (S*f) lies below.
        joint=[S*z-fq*(apu if x<0 else apl)*x-fp*(aqu if y<0 else aql)*y
               for z,x,y in zip(d2,a,b)]
        for acc,row in zip(aa,(d0,d2,joint)):
            for ar,pr in zip(acc,proj):
                _,_,n,v=pr
                ar.extend(project_max(row,v,n))
    results=[]
    for acc,den,name in zip(aa,(f,f,S*f),('old pair excess','primitive pair excess','joint block upper')):
        vv=[]
        for ar,pr in zip(acc,proj):
            value=lp_upper(ar,(p,q),pr,den);vv.append((value,pr[0]))
            print(name,'wheel',pr[0],'value',ceilq(value),flush=True)
        value,t=min(vv);results.append(value);print('BEST',name,ceilq(value),t,flush=True)
    old=2*sum(z[0] for z in scost)+results[0]
    converted=sum(z[1] for z in scost)+results[1]
    joint=results[2]
    print('old per-hit, global primitive separated, same-c joint block',
          ceilq(old),ceilq(converted),ceilq(joint),flush=True)
    print('best vs old saving',ceilq(old-min(converted,joint)),flush=True)
    L=4823410944433939;ideal=4756962282036834
    budget=3*(L-ideal);print('global budget snapshot',budget,'block fraction',float(min(converted,joint)/budget),flush=True)

if __name__=='__main__':main()
