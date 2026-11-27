# check (19): normalized inner product over {all chars mod v} x {primitive chars mod u}
import cmath, math, itertools
def prim_root(p):
    for g in range(2,p):
        if all(pow(g,(p-1)//q,p)!=1 for q in range(2,p) if (p-1)%q==0 and all(q%r for r in range(2,q))): return g
def chars_mod_p(p):
    g = prim_root(p); ind = {}
    x = 1
    for k in range(p-1): ind[x]=k; x = x*g % p
    out = []
    for j in range(p-1):
        out.append(lambda n, j=j, p=p, ind=ind: 0 if n%p==0 else cmath.exp(2j*cmath.pi*j*ind[n%p]/(p-1)))
    return out  # index 0 = principal
v_primes=[7]; u_primes=[3,5]
fam=[]
for cv in itertools.product(*[chars_mod_p(p) for p in v_primes]):
    for cu in itertools.product(*[chars_mod_p(p)[1:] for p in u_primes]):
        fam.append(cv+cu)
M = 7*3*5; phiM = 6*2*4
err=0
for a in range(1,M):
    if math.gcd(a,M)!=1: continue
    for b in range(1,M):
        if math.gcd(b,M)!=1: continue
        s = sum(math.prod(c(a) for c in ch)*math.prod(c(b).conjugate() for c in ch) for ch in fam)/phiM
        n = a-b
        f = (1 if n%7==0 else 0)*math.prod(((1 if n%p==0 else 0) - 1/(p-1)) for p in u_primes)
        err=max(err,abs(s-f))
print("max |inner - formula(19)| =", err, " family size", len(fam), "= phi(v)*prod(p-2) =", 6*1*3)
