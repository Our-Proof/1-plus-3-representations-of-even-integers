"""Strict eight-bin upper integrals for the 7# empty auxiliary mask."""
from math import isqrt
B=401*10**16
SCALE=10**12
triples=(789690860987551,1765317398189595,2811353603656985,
         3903027638932943,5028214630732028,6180466521520583,
         7354767842525014,8293524283685130)

def envelope(U,power=1,D=4):
    # Upper endpoint of each cumulative count, left endpoint of the weight.
    counts=[0,*U]
    result=0
    for i in range(len(U)):
        numerator=B*(len(U)-i)
        denominator=(B-2)*len(U)
        low,high=0,SCALE
        while high-low>1:
            mid=(high+low)//2
            if mid**D*denominator**power>=SCALE**D*numerator**power: high=mid
            else: low=mid
        result+=(counts[i+1]-counts[i])*high
    return (result+SCALE-1)//SCALE

if __name__=='__main__':
    U=[u+(21416841962 if (j+1)*B//8>=40000**4 else 0) for j,u in enumerate(triples)]
    for a in range(1,5):
        print(a,4,envelope(U,a))
