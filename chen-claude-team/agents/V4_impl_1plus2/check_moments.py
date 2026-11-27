import sys, pickle, math
sys.dont_write_bytecode=True
sys.path.insert(0, r'e:\code\chen\chen-claude-team\review_1plus2\snapshot')
from fractions import Fraction as Q
from ordinary_inclusion import prefix_conductor_moments
caps=pickle.load(open('trees.pkl','rb'))
SC=10**28
def mine(rec):
    primes=rec['primes']
    A={}   # f(mask)->Fraction sum mu(d)/phi(d)
    phi={0:1}; 
    def visit(node,mask,ph,depth):
        if node.prime_index>=0:
            mask|=1<<node.prime_index; ph*= primes[node.prime_index]-1
        s=1 if depth%2==0 else -1
        # add s/ph to every submask f of mask
        sub=mask
        while True:
            A[sub]=A.get(sub,0)+Q(s,ph)
            if sub==0: break
            sub=(sub-1)&mask
        for c in node.children: visit(c,mask,ph,depth+1)
    visit(rec['tree'],0,1,0)
    mass=pm=logm=logpm=Q(0); maxlog=0
    for f,val in A.items():
        ph=1; lg=0; pr=1
        for i,p in enumerate(primes):
            if f>>i&1: ph*=p-1; lg+=math.log(p); pr*=p-2
        mass+=ph*abs(val); pm+=pr*abs(val)
        logm+=ph*abs(val)*Q(lg); logpm+=pr*abs(val)*Q(lg)
    return float(mass),float(pm),float(logm),float(logpm)
worst=[0]*4
cnt=0
for k,rec in enumerate(caps):
    if k%7: continue
    if rec['tree'].children==():continue
    code=prefix_conductor_moments(rec['primes'],rec['tree'])
    c=(code.absolute/SC,code.primitive/SC,code.log_absolute/SC,code.log_primitive/SC)
    m=mine(rec)
    cnt+=1
    for i in range(4):
        r=c[i]/m[i] if m[i] else 1
        worst[i]=min(worst[i],r) if worst[i] else r
        if r<1-1e-9: print('CODE BELOW MINE',k,i,c[i],m[i])
print(cnt,'trees; min code/mine ratios',worst)
