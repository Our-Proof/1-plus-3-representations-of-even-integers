"""Extend a certified prime library by verifying only the new complementary prime."""
from math import gcd, isqrt
from pathlib import Path
import argparse
from r07_dyadic import check_row,lucas_trace
from r07_reuse import probable_filter,jacobi

HERE=Path(__file__).resolve().parent
H=4*10**18
FILES=('lead_dyadic.tsv','r07_reuse.tsv')


def prime_factors(limit):
    flag=bytearray([1])*(limit+1);flag[:2]=b'\0\0'
    for i in range(2,isqrt(limit)+1):
        if flag[i]:flag[i*i::i]=bytes((limit-i*i)//i+1)
    return [i for i in range(2,limit+1) if flag[i]]


def bank(check):
    known=set();keys=set()
    for name in FILES:
        for line in (HERE/name).read_text().splitlines():
            if not line or line[0]=='#':continue
            row=tuple(map(int,line.split()));c,k,m,a,w,t=row
            p=(a<<m)+1;q=(c<<k)-p
            if check:check_row(*row)
            known.update((p,q));keys.add((c,k))
    return known,keys


def smooth(n,sign,ps,probable):
    x=n-sign;factors=[]
    for p in ps:
        if x%p:continue
        power=1
        while x%p==0:x//=p;power*=p
        factors.append((power,p))
        if x==1:break
    if x>1 and x.bit_length()<=32 and probable(x):
        factors.append((x,x))
    F=1;selected=[]
    for power,p in sorted(factors,reverse=True):
        F*=power;selected.append(p)
        if (F-1)**2>n:return tuple(selected)
    return ()


def unit(n,sign,factors,a):
    e=n-sign
    if sign==1:
        return (pow(a,e,n)==1 and
                all(gcd(pow(a,e//s,n)-1,n)==1 for s in factors))
    if gcd(a*a-4,n)!=1:return False
    if e%4==0 and 2 in factors:
        if lucas_trace(e//4,a,n)!=0:return False
        factors=[s for s in factors if s!=2]
    elif lucas_trace(e,a,n)!=2:return False
    return all(gcd(lucas_trace(e//s,a,n)-2,n)==1 for s in factors)


def certify(n,sign,factors):
    for a in range(2 if sign==1 else 3,128):
        if sign==1 and 2 in factors and jacobi(a,n)!=-1:continue
        if sign==-1 and jacobi(a*a-4,n)!=-1:continue
        if sign==-1 and 2 in factors and jacobi(a+2,n)!=-1:continue
        if unit(n,sign,factors,a):return a
    return 0


def generate(path):
    original,keys=bank(False)
    ps=prime_factors(10000);probable=probable_filter()
    todo={(c,k) for c in (3,5) for k in range((H//c).bit_length(),723)}-keys
    pending=sorted(original); count=0
    with path.open('w') as f:
        f.write('# c k old_prime sign new_base smooth_prime_divisors\n')
        while todo and pending:
            next_batch=[];tested=0;np=0
            for c,k in sorted(todo.copy()):
                N=c<<k
                # Higher valuation of N-h +/-1 and smaller n need less factorization.
                options=sorted((u for u in pending if 2<u<N-2),
                               key=lambda u:max((N-u-1)&-(N-u-1),(N-u+1)&-(N-u+1)).bit_length(),reverse=True)
                for u in options:
                    n=N-u;tested+=1
                    if not probable(n):continue
                    np+=1
                    for sign in (1,-1):
                        factors=smooth(n,sign,ps,probable)
                        if not factors:continue
                        a=certify(n,sign,factors)
                        if not a:continue
                        f.write(' '.join(map(str,(c,k,u,sign,a,*factors)))+'\n')
                        if n not in original:
                            next_batch.append(n);original.add(n)
                        todo.remove((c,k));count+=1
                        break
                    else:continue
                    break
            print('mixed layer screened/primes/remaining:',tested,np,len(todo),flush=True)
            pending=next_batch
    print('mixed additions',count,'outstanding',sorted(todo),flush=True)


def verify(path):
    known,keys=bank(True)
    count=0
    for line in path.read_text().splitlines():
        if not line or line[0]=='#':continue
        c,k,u,sign,a,*factors=map(int,line.split());N=c<<k;n=N-u
        if u not in known or (c,k) in keys or sign not in (1,-1) or n<3:
            raise ValueError((c,k,'anchoring'))
        e=n-sign;F=1
        if len(factors)!=len(set(factors)):raise ValueError('repeat')
        for s in factors:
            if s<2 or e%s!=0 or any(s%d==0 for d in range(2,isqrt(s)+1)):
                raise ValueError((c,k,'factor',s))
            while e%s==0:e//=s;F*=s
        if (F-1)**2<=n or not unit(n,sign,factors,a):
            raise ValueError((c,k,'certificate'))
        known.add(n);keys.add((c,k));count+=1
    print('verified mixed rows',count,'total for c=3,5',[(c,sum(x==c for x,_ in keys)) for c in (3,5)])


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--generate',action='store_true')
    cli.add_argument('--file',type=Path,default=HERE/'r07_mixed_reuse.tsv')
    args=cli.parse_args()
    (generate if args.generate else verify)(args.file)
