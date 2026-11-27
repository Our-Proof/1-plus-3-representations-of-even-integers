"""Generate or verify Goldbach witnesses for the explicit dyadic families."""
import argparse
from pathlib import Path

HERE = Path(__file__).resolve().parent
H = 4 * 10**18
LAST = 722
LEVELS = (35, 53, 82, 130, 209, 334, 373)


def lucas_trace(index, parameter, modulus):
    """Trace of z^index, where z + z^-1 = parameter."""
    left, right = 2, parameter
    for bit in bin(index)[2:]:
        middle = (left * right - parameter) % modulus
        if bit == '0':
            left, right = (left * left - 2) % modulus, middle
        else:
            left, right = middle, (right * right - 2) % modulus
    return left


def valid(row):
    c, k, m, a, w, t = row
    if not (c > 0 and c % 2 and k >= m >= 2 and a >= 1):
        return False
    n = c << k
    p = (a << m) + 1
    q = n - p
    return (p > 2 and q > 2 and ((1 << m)-1)**2 > n
            and (q+1) % (1 << m) == 0
            and pow(w,(p-1)//2,p) == p-1
            and lucas_trace((q+1)//4,t,q) == 0)


def indices(c):
    return [k for k in range(1,LAST+1) if (c << k) > H]


def verify(path, coeffs):
    rows = [tuple(map(int,line.split())) for line in path.read_text().splitlines()
            if line.strip() and not line.startswith('#')]
    assert [(row[0],row[1]) for row in rows] == [(c,k) for c in coeffs for k in indices(c)]
    assert all(valid(row) for row in rows)
    return len(rows)


def generate(path, coeffs):
    # GMP only screens candidates. The two checks in valid() prove primality.
    import ctypes as ct
    from ctypes.util import find_library
    gmp = ct.CDLL(find_library('gmp'))
    class Integer(ct.Structure):
        _fields_ = [('alloc',ct.c_int),('size',ct.c_int),('digits',ct.c_void_p)]
    z = Integer()
    ptr = ct.byref(z)
    gmp.__gmpz_init(ptr)
    def probable(x):
        gmp.__gmpz_set_str(ptr,format(x,'x').encode(),16)
        return gmp.__gmpz_probab_prime_p(ptr,10) > 0
    pools = {m: [] for m in LEVELS}
    def get(m,i):
        pool = pools[m]
        if i == len(pool):
            a = pool[-1][0]+1 if pool else 1
            while True:
                p=(a<<m)+1
                if probable(p):
                    w=next((j for j in range(2,257) if pow(j,(p-1)//2,p)==p-1),None)
                    if w is not None:
                        pool.append((a,w)); break
                a+=1
        return pool[i]
    with path.open('w') as f:
        f.write('# c k m a w t\n')
        for c in coeffs:
            for k in indices(c):
                n = c<<k
                m = next(m for m in LEVELS if ((1<<m)-1)**2>n)
                assert k>=m
                for i in range(10000):
                    a,w=get(m,i)
                    q=n-(a<<m)-1
                    if q<3: raise ValueError(('pool exhausted',c,k))
                    if not probable(q): continue
                    t=next((j for j in range(3,257) if lucas_trace((q+1)//4,j,q)==0),None)
                    if t is None:continue
                    row=(c,k,m,a,w,t)
                    assert valid(row)
                    f.write(' '.join(map(str,row))+'\n')
                    break
                else: raise ValueError(('no witnesses',c,k))
            f.flush()
            print('completed', c, len(indices(c)), flush=True)
    gmp.__gmpz_clear(ptr)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--generate',action='store_true')
    parser.add_argument('--through',type=int,default=1)
    parser.add_argument('--file',type=Path,default=HERE/'lead_dyadic.tsv')
    args=parser.parse_args()
    coeffs=list(range(1,args.through+1,2))
    if args.generate:generate(args.file,coeffs)
    print('verified dyadic rows:',verify(args.file,coeffs))
