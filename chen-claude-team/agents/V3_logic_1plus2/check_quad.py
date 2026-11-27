# V3_logic_1plus2: checks for fin:9 quadratic Mellin claims
import math, cmath

def K(j, tau):
    s = complex(0.5, tau)
    return 1/((s+j+1)*(s+j+2))

# moments of |K_0| log^j(4+tau) on [0,inf)
def moment(j, T=200000.0):
    # integrate numerically on [0,T] with substitution, then tail
    # use Simpson on log-spaced grid
    tot = 0.0
    # [0,32] fine
    n = 200000
    a, b = 0.0, 32.0
    h = (b-a)/n
    f = lambda t: abs(K(0,t))*math.log(4+t)**j
    s = f(a)+f(b)
    for i in range(1,n):
        s += (4 if i%2 else 2)*f(a+i*h)
    tot += s*h/3
    # [32, T] on log scale
    n = 200000
    la, lb = math.log(32.0), math.log(T)
    h = (lb-la)/n
    g = lambda u: f(math.exp(u))*math.exp(u)
    s = g(la)+g(lb)
    for i in range(1,n):
        s += (4 if i%2 else 2)*g(la+i*h)
    tot += s*h/3
    # tail beyond T: |K0|<=1/tau^2, log(4+tau)<=log tau+4/tau
    L = math.log(T)
    if j==0: tail = 1/T
    elif j==1: tail = (L+1)/T + 2/T**2
    else: tail = (L*L+2*L+2)/T + 8*(2*L+1)/(4*T*T) + 16/(3*T**3)
    return tot + tail

for j,claim in [(0,0.800239960),(1,1.603971914),(2,3.613189351)]:
    m = moment(j)
    print("moment", j, m, "claimed upper", claim, "ok" if m<=claim else "VIOLATION")

# R_j claims: Re R_j >= |R_j|^2 and Re R_j >= R_j(1/2) for 1<=j<=4
worst1 = {}; worst2 = {}
for j in range(1,7):
    w1 = 1e9; w2 = 1e9
    for k in range(0, 400001):
        tau = k*0.005
        R = K(j,tau)/K(0,tau)
        w1 = min(w1, R.real - abs(R)**2)
        w2 = min(w2, R.real - 15/((2*j+3)*(2*j+5)))
    worst1[j]=w1; worst2[j]=w2
    print("j",j,"min(ReR-|R|^2)",w1," min(ReR-R(1/2))",w2, "R(1/2)",15/((2*j+3)*(2*j+5)))

# I_0, I_1, I_2 check versus direct integrals of min(1/|3/2+it|, M/|3/2+it|^2) * log^k(t+4)
delta = 1/1000; M = 2/delta; BM = math.log(M)
I0 = 5/3+BM
I1 = 2/3*math.log(5)+0.5*BM**2+4*(1-1/M)+BM+1+2/M
I2 = 2/3*math.log(5)**2+BM**3/3+16+BM**2+2*BM+2+(4*BM+2)/M+16/(3*M*M)
def kern(t):
    z = abs(complex(1.5,t))
    return min(1/z, M/z**2)
def direct(k, T=1e8):
    n=400000
    la, lb = math.log(1e-6), math.log(T)
    h=(lb-la)/n
    g=lambda u: kern(math.exp(u))*math.log(math.exp(u)+4)**k*math.exp(u)
    s=g(la)+g(lb)
    for i in range(1,n): s+=(4 if i%2 else 2)*g(la+i*h)
    return s*h/3
for k,I in [(0,I0),(1,I1),(2,I2)]:
    print("I",k,"claimed",I,"direct(approx, to 1e8)",direct(k))
