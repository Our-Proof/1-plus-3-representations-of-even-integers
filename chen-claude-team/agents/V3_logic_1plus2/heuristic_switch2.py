# finer heuristic (continuous PNT model) for the one-medium switched principal term, quadratic weight
import math
def principal(L, lz, ly, nq=400, nr=400, nx=400):
    tot = 0.0
    us = [lz + (i+0.5)*(ly-lz)/nq for i in range(nq)]
    for u in us:
        du = (ly-lz)/nq
        vmax = (L-u)/2.0
        if vmax <= ly: continue
        for k in range(nr):
            v = ly + (k+0.5)*(vmax-ly)/nr
            dv = (vmax-ly)/nr
            x0 = math.exp(u+2*v-L)
            # integrate x in [x0,1]
            acc = 0.0
            for m in range(nx):
                x = x0 + (m+0.5)*(1-x0)/nx
                acc += x*(1-x)*(1+math.log(1-x)/L)/(L-u-v+math.log(x))
            acc *= (1-x0)/nx
            tot += acc*du/u*dv/v
    return 3*L*tot   # = (6L/N)*(1/2)*N*... ; coefficient 1/2 included
for L in (42.83, 43.0):
    P = principal(L, 4.0625, 15.1875)
    print("L",L,"raw principal (no sieve factor):",P)
    for name, ratio, T in [("zs=e^4.25", (57/58)*(59/60)*(65/66), 0.068349)]:
        print("   x V(zs)/V(z)=%.5f x (1+T+)=%.5f ->"%(ratio,1+T), P*ratio*(1+T))
