"""Verify replacement candidates at exact shifts for all interval scales."""
from array import array
from math import isqrt
from r05_rescue import W,Q,BOUND,assign,group_rows,solve,small_primes

def phase_table():
    least=array('I',[0])*Q; shifted=array('Q',[0])*Q
    primes=small_primes(isqrt(BOUND))
    for lo in range(3,BOUND+1,1000000):
        n=min(500000,(BOUND-lo)//2+1);flag=bytearray([1])*n
        for p in primes[1:]:
            if p*p>=lo+2*n:break
            j=max((-lo*pow(2,-1,p))%p,(p*p-lo)//2)
            if j<n:flag[j::p]=bytes((n-1-j)//p+1)
        for j,yes in enumerate(flag):
            if not yes:continue
            n=lo+2*j;r=n%Q
            if not least[r]:least[r]=n
            else:
                k=(n-least[r])//(2*Q)
                assert n-least[r]==2*Q*k and k>0
                shifted[r]|=1<<(k-1)
    return shifted

def matches():
    groups=group_rows(assign())
    table=phase_table()
    for colors,cap in [(18,13),(22,10),(28,7),(30,7),(31,6)]:
        failed=0
        for rows in groups.values():
            if solve(rows,table,cap,colors) is None:
                failed+=1
                if failed>=1:break
        print('all groups verified or first failure: #colors, cap, failures',colors,cap,failed,flush=True)
        assert failed==0
if __name__=='__main__':matches()
