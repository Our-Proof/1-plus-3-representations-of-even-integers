"""Independent float checks for the 1+2 manuscript (lead review, 2026-11-27).
Written from the manuscript's formulas only.  Not rigorous; meant to catch
implementation or transcription errors.
  (a) constant -1/16 and pole coefficient 3/5 in (30);
  (b) half-line budget M0, M1, M2, E_AP, E_sw at L = 4600 (tail-proof.tex);
  (c) U_N > 0.74 lower bound route.
"""
import math

EG = math.exp(0.5772156649015329)


def primes(n):
    s = bytearray(b"\1") * (n + 1)
    s[0:2] = b"\0\0"
    for p in range(2, math.isqrt(n) + 1):
        if s[p]:
            s[p * p::p] = bytes((n - p * p) // p + 1)
    return [i for i in range(n + 1) if s[i]]


PR = primes(2_000_000)


def digamma(x):
    r = 0.0
    while x < 20:
        r -= 1 / x
        x += 1
    return r + math.log(x) - 1 / (2 * x) - 1 / (12 * x * x) + 1 / (120 * x ** 4)


# (a) constant in (30)
sig, al = 2.43, 1.93
mzeta = sum(math.log(p) / (p ** sig - 1) for p in PR)
P = PR[-1]
mzeta += P ** (1 - sig) / (sig - 1) * 1.0  # crude tail ~ int log x x^-sig / log x
const_k1 = (-0.5 * math.log(math.pi) + 0.5 * digamma((sig + 1) / 2) + mzeta) / al
const_k0 = (-0.5 * math.log(math.pi) + 0.5 * digamma(sig / 2) + mzeta) / al
const_bound = (-0.5 * math.log(math.pi) + 0.5 * (math.log((sig + 1) / 2) - 1 / (sig + 1)) + mzeta) / al
pole = (1 / sig + 1 / (sig - 1)) / al
print(f"(a) -zeta'/zeta(2.43)={mzeta:.6f}  const(kappa=1, exact psi)={const_k1:.5f}  "
      f"const(kappa=0)={const_k0:.5f}  const(psi bound)={const_bound:.5f}  vs -1/16={-1/16:.5f}")
print(f"    pole coeff={pole:.5f} vs 3/5;  denominator check a^4={al**4:.4f}<=14.0625, 2a^2={2*al*al:.4f}<=8.5")


# (b) linear sieve functions via delay equations: A(s)=sF/(2e^g), B(s)=sf/(2e^g)
H = 1e-4
S_MAX = 8.0
n = int(S_MAX / H) + 1
A = [0.0] * n
B = [0.0] * n
for i in range(n):
    s = i * H
    if s <= 3:
        A[i] = 1.0
    if s <= 2:
        B[i] = 0.0
for i in range(1, n):
    s = i * H
    if s > 2:
        # B'(s) = A(s-1)/(s-1)
        j = int(round((s - 1) / H))
        jp = int(round((s - H - 1) / H))
        B[i] = B[i - 1] + 0.5 * H * (A[j] / (s - 1) + A[jp] / (s - H - 1))
    if s > 3:
        j = int(round((s - 1) / H))
        jp = int(round((s - H - 1) / H))
        A[i] = A[i - 1] + 0.5 * H * (B[j] / (s - 1) + B[jp] / (s - H - 1))


def interp(arr, s):
    x = s / H
    i = int(x)
    t = x - i
    return arr[i] * (1 - t) + arr[i + 1] * t


def F(s):
    return 2 * EG * interp(A, s) / s


def f(s):
    return 2 * EG * interp(B, s) / s


def k(s):
    if s <= 2:
        return 1.0
    if s <= 3:
        return math.exp(2 - s)
    return 3 * math.exp(2 - s) / s


print(f"(b) check: F(2)={F(2):.6f} (2e^g/2={EG:.6f}); f(4)={f(4):.6f} (e^g log3/2={EG*math.log(3)/2:.6f})")
a, b = 0.089, 1 / 3
t, t3 = 0.4786, 0.474
eta, eps, vstar = 0.000392, 1 / 41219, 1e-10
delta = 1e-4
ell = math.log(1 + delta)
L = 4600.0
s0 = t / a
l0 = f(s0) - 108 * eps * k(s0)
w0 = F(s0) + 106 * eps * k(s0)
M0 = (1 - vstar) / a * ((1 + eta) * l0 - 2 * eta * w0)
m = 200000
I1 = 0.0
for i in range(m):
    u = a + (b - a) * (i + 0.5) / m
    I1 += F((t - u) / a) / u
I1 *= (b - a) / m
M1 = (1 + eta) * (1 + 2 / L) * (1 + vstar) / (2 * a * (1 - 1e-15)) * (
    I1 + 106 * eps * math.log(b / a) + 2 * (F((t - b) / a) + 106 * eps) / L ** 2)
c = 0.0
for i in range(m):
    u = a + (b - a) * (i + 0.5) / m
    c += math.log(2 - 3 * u) / (u * (1 - u))
c *= (b - a) / m
M2 = (1 + eta) * (1 + vstar) / 2 * (2 * EG / t3 + 106 * eps / b) * (1 + delta) * (1 + 4 / L) * (
    c + 2 / L ** 2 + (math.log(b / a) + 2 / L ** 2) * (6 * ell / L + 8 / L ** 2))
EAP = 0.2925 / (0.74 * math.sqrt(L))
Esw = 36 * math.sqrt(1 + delta) / (0.74 * ell * L ** 3) + 13 * (1 + delta) * L ** 5 / (0.74 * ell) * math.exp(-a * L / 6)
net = M0 - M1 - M2 - EAP - Esw - 3e-7
print(f"    s0=t/a={s0:.5f} f(s0)={f(s0):.6f} F(s0)={F(s0):.8f}  (t-b)/a={(t-b)/a:.4f} t3/b={t3/b:.4f}")
print(f"    c(a,b)={c:.6f}  int F/u={I1:.6f}")
print(f"    M0={M0:.6f} (cert >= 11.22156617)  M1={M1:.6f} (cert <= 9.09698611)  M2={M2:.6f} (cert <= 2.11281111)")
print(f"    E_AP={EAP:.8f} (cert 0.00582795)  E_sw={Esw:.8f} (cert 0.00000585)  net={net:.6f} (cert >= 0.00593488)")

# support slack at L=4600: log(H_i) - log(D_i * 165/169 * T^(71/16))
T = 5e6
for ti, beta in ((t, 3.5), (t3, 6.0)):
    slack = 0.5 * L - beta * math.log(L) - (ti * L + math.log(165 / 169) + 71 / 16 * math.log(T))
    print(f"    support slack t={ti}: {slack:.4f}")
qplus = 0.165 + 12.683 / L + 254.980 / L ** 2 + 2607.854 / L ** 3 + 11605.056 / L ** 4
print(f"    q_+(4600)+1/(16pi)={qplus + 1/(16*math.pi):.5f} (<0.195);  "
      f"q_+(409.4)={0.165 + 12.683/409.4 + 254.98/409.4**2 + 2607.854/409.4**3 + 11605.056/409.4**4:.5f} (<0.64)")

# (c) U_N route
Cprod = 1.0
for p in PR:
    if p < 3:
        continue
    if p > 1000:
        break
    Cprod *= 1 - 1 / (p - 1) ** 2
print(f"(c) prod_(3<=p<=1000)*(1-1/999)={Cprod*(1-1/999):.6f} (>0.6595)  -> U_N >= {2*Cprod*(1-1/999)/1.782:.6f} (>0.74)")
