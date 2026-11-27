"""Construct additional paired certificates using only the original certified anchors."""
import argparse
from ctypes import CDLL, Structure, byref, c_int, c_void_p
from ctypes.util import find_library
from pathlib import Path
from r07_dyadic import lucas_trace

HERE=Path(__file__).resolve().parent
H=4*10**18


class GmpInt(Structure):
    _fields_=[('allocated',c_int),('size',c_int),('digits',c_void_p)]


def probable_filter():
    lib=CDLL(find_library('gmp'))
    z=GmpInt()
    ref=byref(z)
    lib.__gmpz_init(ref)
    def check(n):
        lib.__gmpz_set_str(ref,format(n,'x').encode(),16)
        return lib.__gmpz_probab_prime_p(ref,8)>0
    return check


def jacobi(a,n):
    a%=n
    sign=1
    while a:
        while a%2==0:
            a//=2
            if n%8 in (3,5):sign=-sign
        if a%4==n%4==3:sign=-sign
        a,n=n%a,a
    return sign if n==1 else 0


def v2(n):
    return (n & -n).bit_length()-1


def sign_cert(n,sign):
    if sign==1:
        for w in range(2,257):
            if jacobi(w,n)==-1 and pow(w,(n-1)//2,n)==n-1:
                return w
    else:
        for t in range(3,257):
            if jacobi(t+2,n)==-1 and jacobi(t-2,n)==1 and lucas_trace((n+1)//4,t,n)==0:
                return t
    return None


def anchors():
    bank={}
    for line in (HERE/'lead_dyadic.tsv').read_text().splitlines():
        if not line.strip() or line.startswith('#'):continue
        c,k,m,a,w,t=map(int,line.split())
        if c!=1 or not 62<=k<=722:continue
        p=(a<<m)+1
        q=(1<<k)-p
        for prime,sign,cert in ((p,1,w),(q,-1,t)):
            bank.setdefault((prime,sign),(prime,sign,v2(prime-sign),cert,k,m))
    return sorted(bank.values(),key=lambda row:(row[1],row[0]))


def run(coefficients,limit,path):
    bank=anchors()
    probable=probable_filter()
    keys={prime for prime,_,_,_,_,_ in bank}
    print('distinct old anchors',len(keys),sum(s==1 for _,s,_,_,_,_ in bank),sum(s==-1 for _,s,_,_,_,_ in bank),flush=True)
    with path.open('w') as f:
        f.write('# c k m a w t\n')
        for c in coefficients:
            counts=[0,0,0,0,0]
            matched=[]
            last=722;first=(H//c).bit_length()
            for k in range(first,last+1):
                N=c<<k
                floor=(N.bit_length()+1)//2
                eligible=[row for row in bank if row[0]<N-2 and min(k,row[2])>=floor
                          and ((1<<min(k,row[2]))-1)**2>N]
                # Prefer large minus anchors. They minimize the cost of certifying
                # the remaining plus side and preserve their Lucas certificate.
                # Alternate sides to give each old library a share of the budget.
                sides=[[row for row in eligible if row[1]==s] for s in (-1,1)]
                sides[0].reverse()
                seen=0
                for i in range(max(map(len,sides),default=0)):
                    if seen>=limit:break
                    for side in sides:
                        if i>=len(side) or seen>=limit:continue
                        prime,sign,v,cert,oldk,oldm=side[i]
                        other=N-prime
                        seen+=1
                        counts[3]+=1
                        if not probable(other):continue
                        cc=sign_cert(other,-sign)
                        if cc is None:continue
                        m=min(k,v)
                        positive=prime if sign==1 else other
                        a=(positive-1)>>m
                        w,t=(cert,cc) if sign==1 else (cc,cert)
                        f.write(f'{c} {k} {m} {a} {w} {t}\n')
                        counts[0 if sign==1 else 1]+=1
                        counts[2]+=m>oldm
                        counts[4]+=other in keys
                        matched.append(k)
                        break
                    else:continue
                    break
            print(c,first,last,len(matched),counts,'bounds',matched[:1],matched[-1:],flush=True)


def extend(coefficients,path):
    old={row[0] for row in anchors()}
    present=set()
    fresh=[]
    for line in path.read_text().splitlines():
        if not line.strip() or line.startswith('#'):continue
        c,k,m,a,w,t=map(int,line.split()); present.add((c,k))
        p=(a<<m)+1
        for prime,sign,cert in ((p,1,w),((c<<k)-p,-1,t)):
            if prime not in old:
                old.add(prime)
                fresh.append((prime,sign,v2(prime-sign),cert))
    want={(c,k) for c in coefficients for k in range((H//c).bit_length(),723)}-present
    probable=probable_filter()
    with path.open('a') as stream:
        depth=1
        while fresh and want:
            next_batch=[]
            previous=len(want)
            tested=0
            for c,k in sorted(want.copy()):
                n=c<<k
                for prime,sign,v,cert in fresh:
                    if prime>=n-2:continue
                    m=min(k,v)
                    if ((1<<m)-1)**2<=n:continue
                    other=n-prime
                    tested+=1
                    if not probable(other):continue
                    cc=sign_cert(other,-sign)
                    if cc is None:continue
                    positive=prime if sign==1 else other
                    a=(positive-1)>>m
                    w,t=(cert,cc) if sign==1 else (cc,cert)
                    stream.write(f'{c} {k} {m} {a} {w} {t}\n')
                    if other not in old:
                        old.add(other)
                        next_batch.append((other,-sign,v2(other+sign),cc))
                    want.remove((c,k))
                    break
            print('reuse depth',depth,'candidates tested',tested,'new',previous-len(want),'remaining',len(want),flush=True)
            fresh=next_batch
            depth+=1
    print('remaining by group',[(c,sum(x==c for x,_ in want)) for c in coefficients])
    return want


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--c',nargs='+',type=int,default=[3,5])
    cli.add_argument('--limit',type=int,default=2000)
    cli.add_argument('--file',type=Path,default=HERE/'r07_reuse.tsv')
    cli.add_argument('--extend-only',action='store_true')
    args=cli.parse_args()
    if not args.extend_only:
        run(args.c,args.limit,args.file)
    extend(args.c,args.file)
