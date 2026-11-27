"""Reconstruct just one 101-scaling row by exact trial division, independently of the large residue sieve."""
import sys
from math import gcd,isqrt
from r05_rescue import W,Q,A,B,BOUND,assign,group_rows,solve,small_primes

def local_rows(rows):
    ps=small_primes(isqrt(BOUND))
    actual={}
    for _,_,cls in rows:
        if cls in actual:continue
        prim=[]
        for n in range(cls,BOUND+1,Q):
            if n<3 or n%2==0:continue
            for q in ps:
                if q*q>n:prim.append(n);break
                if n%q==0:break
            else:prim.append(n)
        assert prim
        actual[cls]=prim
    masks={};reps={}
    for cls,values in actual.items():
        d1=values[0];mask=0
        for d in values:
            b=(d1-d)*pow(101,-1,17)%17
            if b:
                mask|=1<<(b-1)
                reps.setdefault((cls,b),d)
        masks[cls]=mask
    chosen=solve(rows,masks,16)
    assert chosen is not None
    return [(s,r,cls,actual[cls][0],reps[(cls,b)] if b else None,b) for (s,r,cls),b in zip(rows,chosen)]


def crt(mods):
    n=0;m=1
    for a,q in mods:
        n+=m*((a-n)*pow(m,-1,q)%q);m*=q
    return n,m


def main():
    owners=assign();grouped=group_rows(owners)
    if len(sys.argv)>1:
        n=int(sys.argv[1]);assert A<n<=B and n%2==0
        r=n%101;s=n%W
        if not r or (r-1)%5>=len(owners[s]):print('unscheduled cell',s,r);return
        t=owners[s][(r-1)%5]
        row=next(row for row in local_rows(grouped[t]) if row[0]==s and row[1]==r)
    else:
        t=1
        row=next(row for row in local_rows(grouped[t]) if row[4] and gcd(row[0],W)==1)
        s,r,cls,d1,d2,b=row
        n,m=crt([(0,2),(s,W),(r,101),(d1,17),(d2,19)])
        n+=((A+B)//2-n+m-1)//m*m
    s,r,cls,d1,d2,b=row
    print('N, s,r,t, first, spare, b',n,s,r,t,d1,d2,b)
    assert n%W==s and n%101==r and d1%Q==cls
    if (n-d1)%17:
        print('test', (n-d1)//101)
    elif d2:
        p=(n-d2)//101
        assert p%17==b
        print('first/17, chosen quotient, chosen/19 and remainder',(n-d1)//(101*17),p,divmod(p,19))
    else:print('no rescue assigned')

if __name__=='__main__':main()
