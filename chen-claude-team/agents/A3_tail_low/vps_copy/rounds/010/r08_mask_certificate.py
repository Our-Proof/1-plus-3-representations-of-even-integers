"""Recognize exact prime divisibility masks and count them in a window."""
from itertools import combinations
from math import prod
def count(A,B,divides,avoids):
    step=prod(divides)
    if set(divides)&set(avoids):return 0
    Q=tuple(sorted(avoids))
    def copr(x,j):
        if x==0 or j==0:return x
        return copr(x,j-1)-copr(x//Q[j-1],j-1)
    return copr(B//step,len(Q))-copr((A-1)//step,len(Q))
if __name__=='__main__':
    Q=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89]
    for f in [(11,),(11,17),(11,19),(13,17)]:
        print(f,count(401*10**16,402*10**16,(2,3,5)+f,sorted(set(Q)-set(f))))
