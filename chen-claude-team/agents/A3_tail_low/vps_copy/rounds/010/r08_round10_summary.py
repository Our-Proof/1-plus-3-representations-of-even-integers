"""Disjoint population counts for the new 330-divisor families."""
from itertools import combinations
from math import prod
A,B=401*10**16,402*10**16
def div(d):return B//d-(A-1)//d
def targeted(primes):
    total=0
    for size in range(1,len(primes)+1):
        for qs in combinations(primes,size):
            m=330*prod(qs)
            total+=(-1)**(size-1)*(div(m)-div(7*m))
    return total
if __name__=='__main__':
    for part in [(13,),(17,),(19,),(13,17),(13,17,19)]:
        print(part,targeted(part))
