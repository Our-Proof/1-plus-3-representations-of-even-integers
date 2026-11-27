# heuristic size of the switched principal term at the first cell (sanity only)
import math
L=43.0; lz=4.0625; ly=15.1875
a0, a1 = lz/L, ly/L
def inner(al):
    c=1-al; b0=a1
    if c/2<=b0: return 0.0
    return (1/c)*math.log((c-b0)/b0)
n=20000; s=0
for i in range(n):
    al=a0+(i+0.5)*(a1-a0)/n
    s+=inner(al)/al*(a1-a0)/n
print("one-medium integral (coef 1/2 applied):", 0.5*s)
# ordinary half-upper heuristic: 0.5*sum_{z<q<=y} 1/(q-1) ~ 0.5*log(ly/lz)
print("half-upper heuristic:", 0.5*math.log(ly/lz))
