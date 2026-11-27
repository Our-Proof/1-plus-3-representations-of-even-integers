"""A2_tail_base: independent recomputation of the MAIN TERMS of the trapezoid-weight budgets
([1600,1800] and [1500,1600]); AP / rectangle costs are quoted from the project output.
usage: python recompute_trapezoid.py"""
import math
from recompute_selberg import main_terms
T = 1.5e6
def ts(L0, beta):
    cost = [math.log(3 / 25) + (94 / 16 - 1) * math.log(T), math.log(3 / 25) + (72 / 16 - 1) * math.log(T), 0.0, 0.0]
    return tuple(.5 - (cost[i] + beta[i] * math.log(L0) + .04) / L0 for i in range(4))
rho = 1001 / 1002
for L0, L1, t, proj in (
    (1600, 1800, (.443676, .464935, .493612, .463086), (10.7035806046, 8.0077507920, 2.6221973416, .0584331575, .00214069676 + .00863755617, .0000366385, .00438342)),
    (1500, 1600, (.44005468264, .46264651830, .49324517057, .46925780770), (10.6998536536, 8.0347341729, 2.5882450730, .0576778743, .00211141225 + .00944214449, .00417981421, .00346216))):
    for gain in (0.0, 1.26 / L1):
        M0, M1, M2, M3 = main_terms(L0, .093, .314, .212, t, 1e-3, gainS=gain, gainT=2 * gain, Alo=rho * (1 - 1e-12), Ahi=rho)
        net = M0 - M1 - M2 - M3 - proj[4] - proj[5] - 1e-6
        print(f"L0={L0} gain={gain:.6f}: mine M0={M0:.8f} M1={M1:.8f} M2={M2:.8f} M3={M3:.8f} | net with project AP+rect = {net:.8f}")
    print(f"         project: M0={proj[0]:.8f} M1={proj[1]:.8f} M2={proj[2]:.8f} M3={proj[3]:.8f} | net {proj[6]}")
    # implied betas (support slack .04) for information
    cost = [math.log(3 / 25) + (94 / 16 - 1) * math.log(T), math.log(3 / 25) + (72 / 16 - 1) * math.log(T), 0, 0]
    print("         implied beta_i:", [round(((.5 - t[i]) * L0 - cost[i] - .04) / math.log(L0), 4) for i in range(4)])
