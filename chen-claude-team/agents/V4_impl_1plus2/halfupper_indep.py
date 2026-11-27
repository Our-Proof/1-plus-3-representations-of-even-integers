import sys, math, time, pickle
sys.dont_write_bytecode=True
sys.path.insert(0, r'e:\code\chen\chen-claude-team\review_1plus2\snapshot')
from fractions import Fraction as Q
# --- own prime sieve up to 4.2M
LIM=4_300_000
sv=bytearray([1])*(LIM+1); sv[0]=sv[1]=0
for i in range(2,int(LIM**.5)+1):
    if sv[i]: sv[i*i::i]=bytearray(len(sv[i*i::i]))
allp=[i for i in range(3,LIM+1) if sv[i]]   # odd primes
h=1/16; a=42.83; b=43.0
zbin,ybin,cap=65,243,397
spr=[p for p in allp if p<=58]; n_s=len(spr)
cost=[math.ceil(math.log(p)/h-1e-12) for p in spr]
Vlo=1.0
for p in spr: Vlo*=1-1/(p-1)
unit=6/Vlo*math.exp(-a/2)
extra=(3*b*b+30*b+50)*math.exp(-a/2)
def coef(L,minlog=None):
    pl=L if minlog is None else minlog
    return max(0.6, 50/193*L-115/386+0.6*math.exp(-pl/2))+extra
# bins
def binof(p):   # smallest j with p<=e^{jh}
    j=math.ceil(math.log(p)/h-1e-12)
    # fix boundary
    while math.exp((j-1)*h)>=p: j-=1
    while math.exp(j*h)<p: j+=1
    return j
nb={}; mb={}; m2b={}
for p in allp:
    if p<=58: continue
    j=binof(p)
    if j>ybin: break
    nb[j]=nb.get(j,0)+1; mb[j]=mb.get(j,0)+1/(p-1); m2b[j]=m2b.get(j,0)+1/(p*(p-1))
# brute Rosser upper for all K
def acc_stats(K,side):
    cnt=0; tot=0.0
    terms=[]
    def rec(lim,c,r,gd):
        nonlocal cnt
        cnt+=1; terms.append((1 if r%2==0 else -1)*gd)
        for i in range(lim-1,-1,-1):
            j=cost[i]; step=r+1
            tested=(step%2==1) if side==0 else (step%2==0)
            if c<j or (tested and not c>3*j): continue
            rec(i,c-j,r+1,gd/(spr[i]-1))
    rec(n_s,K,0,1.0)
    return cnt, math.fsum(terms)/Vlo-1
t0=time.time()
gap0=[0]*(cap+1); cnt0=[1]*(cap+1)
for K in range(cap+1):
    c,g=acc_stats(K,0)
    cnt0[K]=c; gap0[K]=max(g,0.0) if K>=0 else 0
print('rosser upper table done',time.time()-t0, 'gap0[336]',gap0[336],'cnt',cnt0[336])
pickle.dump((gap0,cnt0),open('rosser_upper_tab.pkl','wb'))
