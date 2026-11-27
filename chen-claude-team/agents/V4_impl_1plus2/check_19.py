import sys, random, cmath, math, itertools
sys.argv=['x']
src=open('check_meansq.py',encoding='utf-8').read().split('window=[p for')[0]
exec(src)
random.seed(1)
P=[p for p in range(200,3000) if isp(p)]
bad=0;n=0
for v,u in [(1,3),(3,5),(5,3),(7,15),(1,21),(15,7),(3,35),(1,105),(5,21),(9//3,11)]:
    pv=factor(v); pu=factor(u); qs=pv+pu
    tabs={q:dlog_table(q) for q in qs}
    ranges=[range(q-1) for q in pv]+[range(1,q-1) for q in pu]
    chars=list(itertools.product(*ranges))
    for _ in range(200):
        p,p2=random.sample(P,2)
        if random.random()<.5:   # force difference divisible by some of v,u
            m=random.choice([1,3,5,7,15,21,35,105,v,u,v*u])
            p2=p+ m*2*random.randint(1,40)
            if not isp(p2) or gcd(p2,v*u)>1 or gcd(p,v*u)>1: continue
        if gcd(p,v*u)>1 or gcd(p2,v*u)>1: continue
        s=0
        for ks in chars:
            ang=sum(2*math.pi*k*(tabs[q][p%q]-tabs[q][p2%q])/(q-1) for q,k in zip(qs,ks))
            s+=cmath.exp(1j*ang)
        s/=phi(v*u)
        nn=p-p2
        f=1.0 if nn%v==0 else 0.0
        for q in pu: f*= (1 if nn%q==0 else 0)-1/(q-1)
        n+=1
        if abs(s-f)>1e-9: bad+=1
print('pairs',n,'mismatches with (19):',bad)
# identity C(u)
for u in (1,3,5,15,21,105,1155):
    pu=factor(u)
    divs=[(1,1)]
    for q in pu: divs+=[(d*q,c*(q-3)) for d,c in divs]
    lhs=sum(c/d for d,c in divs)/phi(u)
    rhs=1/phi(u)
    for q in pu: rhs*=2-3/q
    assert abs(lhs-rhs)<1e-12
print('C(u) identity ok')
