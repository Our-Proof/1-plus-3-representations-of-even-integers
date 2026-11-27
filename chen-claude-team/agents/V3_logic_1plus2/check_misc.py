import cmath, math
def cdigamma(z):
    r = 0
    while abs(z) < 30 or z.real < 15:
        r -= 1/z; z += 1
    z2 = 1/(z*z)
    return r + cmath.log(z) - 0.5/z - z2*(1/12 - z2*(1/120 - z2*(1/252 - z2*(1/240 - z2/132))))
# fin:5: Re psi((1.2+kappa+iv)/2) <= 2+log(|v|+4)
worst = -1e9
for kappa in (0,1):
    for i in range(0, 200001):
        v = i*0.01
        w = complex(1.2+kappa, v)/2
        d = cdigamma(w).real - (2+math.log(v+4))
        worst = max(worst, d)
print("max Re psi - (2+log(|v|+4)) over v in [0,2000]:", worst)
# full (10) RHS check: 0.5log(1/pi)+0.5Re psi + 5.1 <= 0.5 log(|v|+4) + 6 ?
worst = -1e9
for kappa in (0,1):
    for i in range(0, 200001):
        v = i*0.01
        w = complex(1.2+kappa, v)/2
        lhs = -0.5*math.log(math.pi) + 0.5*cdigamma(w).real + 5.1
        worst = max(worst, lhs - (0.5*math.log(v+4)+6))
print("(10) slack (should be <=0):", worst)
# fin:5 prime powers k>=3 constant
s = 0.0
for k in range(3, 200):
    e = 2*k/5
    # sum_{n>=2} n^-e
    if e > 1:
        tail = sum(n**-e for n in range(2, 20000)) + 20000**(1-e)/(e-1)
        s += tail/k
print("sum_{n>=2,k>=3} n^{-2k/5}/k =", s, "(claimed <= 7)")
# fin:9 gamma finite parts
g = 0.5772156649015329
def rdig(x):
    r=0
    while x<20: r-=1/x; x+=1
    x2=1/(x*x); return r+math.log(x)-0.5/x-x2*(1/12-x2*(1/120-x2/252))
print("psi(3/2)=",rdig(1.5)," psi(1/2)+2=",rdig(0.5)+2, " -gamma+1=",1-g)
print("2+gamma-log(4pi) =", 2+g-math.log(4*math.pi))
print("0.5375 log5 + 5.3879 =", 0.5375*math.log(5)+5.3879)
