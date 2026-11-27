# V3_logic_1plus2: numeric checks of constants in finite-proof.tex
# float-based (no mpmath available); margins compared with explicit slack.
import math

def primes_upto(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]

P = primes_upto(2_000_000)

def digamma(x):
    # asymptotic with recurrence, accurate to ~1e-15
    r = 0.0
    while x < 20:
        r -= 1/x; x += 1
    x2 = 1/(x*x)
    r += math.log(x) - 0.5/x - x2*(1/12 - x2*(1/120 - x2*(1/252 - x2*(1/240 - x2/132))))
    return r

print("=== fin:18 (30) constant ===")
alpha = 1.93; sigma = 0.5+alpha
S128 = sum(math.log(p)/(p**sigma-1) for p in P if p<=128)
rem = 128**(1-sigma)/(1-128**(-sigma))*(math.log(128)/(sigma-1)+1/(sigma-1)**2)
Sfull = sum(math.log(p)/(p**sigma-1) for p in P)
print("sum_{p<=128}", S128, "rem bound", rem, "total bound", S128+rem, " 'true' -zeta'/zeta(2.43) approx", Sfull)
x = (sigma+1)/2
psi_bd = math.log(x)-1/(2*x)
print("psi((s+1)/2) true", digamma(x), "bound", psi_bd, " psi(s/2) true", digamma(sigma/2))
const = (-0.5*math.log(math.pi) + 0.5*psi_bd + S128 + rem)/alpha
print("constant (paper recipe)", const, " vs -1/16 =", -1/16, " slack", -1/16-const)
const_true_odd = (-0.5*math.log(math.pi) + 0.5*digamma(x) + Sfull)/alpha
print("constant with true psi, kappa=1", const_true_odd)
print("pole coeff", (1/sigma+1/(sigma-1))/alpha, "< 0.6")
print("50/193 =", 50/193, " 1/(2alpha) =", 1/(2*alpha))
print("denominator check 15/4 >= alpha^2:", 15/4, alpha**2)

print("=== fin:9 (16) per-degree constant ===")
v = 0.5*math.log(sigma/(2*math.pi)) - 1/(4*sigma)
print("per-degree", v, " < -23/40 =", -23/40, v < -23/40)
print("115/386 =", 115/386, " (23/40)/alpha =", (23/40)/alpha)
# check psi(x) <= log x - 1/(2x)
for xx in [0.6,1.0,1.215,1.715,2.43,5.0]:
    print(" psi", xx, digamma(xx), math.log(xx)-1/(2*xx))

print("=== fin:5 (10) constants ===")
s=1.2
z=sum(n**-s for n in range(1,2000000)) + (2000000**(1-s))/(s-1)  # crude tail
zp=sum(math.log(n)*n**-s for n in range(2,2000000)) + 2000000**(1-s)*(math.log(2000000)/(s-1)+1/(s-1)**2)
print("-zeta'/zeta(1.2) approx", zp/z, " bound 1/(s-1)^2+1/(e s) over 1/(s-1):", (1/(s-1)**2+1/(math.e*s))*(s-1))

def mzeta_ratio(s, M=64):
    d=s-1
    num=sum(math.log(n)*n**-s for n in range(2,M+1)) + M**(-d)*(math.log(M)/d+1/d**2)
    den=sum(n**-s for n in range(1,M+1)) + (M+1)**(-d)/d
    return num/den
for a in [0.7,1.0,1.35]:
    s=0.5+a
    D=mzeta_ratio(s)
    # better estimate of true -zeta'/zeta(s) via primes
    tru=sum(math.log(p)/(p**s-1) for p in P)
    G=2*D+1/(3*s*s)-math.log(6.28)
    print(" alpha",a,"sigma",s,"D_sigma(M=64)",D,"true approx",tru,"G=",G)
print("G_0.7 claimed 7.321177325, G_1 1.325453322, G_1.35 0")
