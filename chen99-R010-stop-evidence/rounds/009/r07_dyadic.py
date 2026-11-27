"""Verify Proth/Lucas rows by integer exponentiation and 2-by-2 matrices."""
import argparse
from pathlib import Path

HERE = Path(__file__).resolve().parent


def multiply(x, y, n):
    a,b,c,d=x
    e,f,g,h=y
    return ((a*e+b*g)%n,(a*f+b*h)%n,(c*e+d*g)%n,(c*f+d*h)%n)


def lucas_trace(index, t, modulus):
    # The companion matrix has characteristic polynomial X^2-tX+1.
    power=(t%modulus,modulus-1,1,0)
    result=(1,0,0,1)
    while index:
        if index&1:
            result=multiply(result,power,modulus)
        index>>=1
        if index:
            power=multiply(power,power,modulus)
    return (result[0]+result[3])%modulus


def check_row(c,k,m,a,w,t):
    if c<=0 or c%2==0 or not 2<=m<=k or a<=0:
        raise ValueError("invalid positive odd coefficient or dyadic exponents")
    shift=1<<m
    n=c<<k
    p=a*shift+1
    q=n-p
    if not (q>=3 and q%shift==shift-1 and (shift-1)**2>n):
        raise ValueError("invalid Lucas cofactor, or inadequate factor-size bound")
    if pow(w,(p-1)//2,p)!=p-1:
        raise ValueError("Proth half-power did not reach -1")
    if lucas_trace((q+1)//4,t,q)!=0:
        raise ValueError("Lucas companion trace did not vanish")
    return p,q


def verify_file(path, coefficients, first, last):
    if last<1 or not coefficients or any(c<=0 or c%2==0 for c in coefficients):
        raise ValueError("expected positive odd coefficients and exponent ceiling")
    starts={c:(first if first is not None else max(1,((4*10**18)//c).bit_length()))
            for c in coefficients}
    if any(k<1 or k>last for k in starts.values()):
        raise ValueError("empty required exponent range")
    keys=set()
    for lineno,line in enumerate(path.read_text().splitlines(),1):
        fields=line.partition('#')[0].split()
        if not fields or fields==['c','k','m','a','w','t']:
            continue
        try:
            c,k,m,a,w,t=map(int,fields)
            if (c,k) in keys:
                raise ValueError("duplicate target")
            check_row(c,k,m,a,w,t)
        except ValueError as err:
            raise ValueError(f"{path} line {lineno}: {err}") from err
        keys.add((c,k))
    required={(c,k) for c in coefficients for k in range(starts[c],last+1)}
    missing=sorted(required-keys)
    if missing:
        raise ValueError(f"{len(missing)} absent targets, first {missing[:8]}")
    print(f"Verified {len(keys)} distinct rows, with all {len(required)} requested targets.")


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('file',nargs='?',type=Path,default=HERE/'lead_dyadic.tsv')
    parser.add_argument('--c',nargs='+',type=int,default=[1])
    parser.add_argument('--first',type=int,help='defaults to the first k with c*2^k > 4e18')
    parser.add_argument('--last',type=int,default=722)
    args=parser.parse_args()
    verify_file(args.file,args.c,args.first,args.last)
