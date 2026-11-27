import sys, pickle
sys.dont_write_bytecode=True
sys.path.insert(0, r'e:\code\chen\chen-claude-team\review_1plus2\snapshot')
from fractions import Fraction as Q
from ordinary_inclusion import Prefix
caps=pickle.load(open('trees.pkl','rb'))
primes=caps[0]['primes']; n=len(primes)
print('primes',list(primes)[:3],'..',primes[-1],n)
g=[Q(1,p-1) for p in primes]
V=1
for x in g: V*=1-x
# measure on subsets: product measure
import itertools
# precompute subset probabilities via mask (n=16 -> 65536)
N=1<<n
prob=[None]*N
# iterative
prob[0]=V
# P(S)=V*prod_{p in S} g/(1-g)
r=[x/(1-x) for x in g]
for m in range(1,N):
    lb=m&-m; i=lb.bit_length()-1
    prob[m]=prob[m^lb]*r[i]
def accepted(tree):
    out=[]
    def visit(node,mask,depth):
        if node.prime_index>=0:
            mask|=1<<node.prime_index
        out.append((mask,1 if depth%2==0 else -1))
        for c in node.children: visit(c,mask,depth+1)
    visit(tree,0,0)
    return out
def check(rec):
    acc=accepted(rec['tree'])
    # f(S)=sum_{d subset S} mu(d): compute via array
    f=[0]*N
    for m,s in acc: f[m]+=s
    # subset-sum transform (zeta)
    for i in range(n):
        bit=1<<i
        for m in range(N):
            if m&bit: f[m]+=f[m^bit]
    ok=all(f[m]>=(1 if m==0 else 0) for m in range(N))
    Ef=sum(f[m]*prob[m] for m in range(N))
    gap=Ef/V-1
    return ok,max(f),min(f),float(gap),rec['gap']/1e28,len(acc)
seen=set()
worst=(0,)
bad=0;mx=0
rows=[]
for k,rec in enumerate(caps):
    key=(rec['gap'],str(rec['tree'])[:200])
    ok,mxf,mnf,gap,cg,na=check(rec)
    rows.append((ok,mxf,mnf,gap,cg,na))
    if not ok: bad+=1
    mx=max(mx,mxf)
    if gap>cg*(1+1e-12)+1e-15: print('GAP EXCEEDS CODE', k,gap,cg)
print('trees',len(caps),'bad majorant',bad,'max f',mx)
import collections
print('distinct max f:',collections.Counter(r[1] for r in rows))
print('sample',rows[:3], rows[-3:])
print('min ratio exactgap/codegap',min(r[3]/r[4] for r in rows if r[4]>0))
