"""Cover the targets left by anchor reuse. Sieve seed and complement together."""
from pathlib import Path
from r07_reuse import sign_cert,probable_filter
from r07_mixed_reuse import bank,prime_factors,H

HERE=Path(__file__).resolve().parent
BLOCK=16384
SMALL=prime_factors(997)[1:]


def sieve_pair(lo,hi,roots):
    mask=bytearray([1])*(hi-lo)
    for p,r in roots:
        i=(r-lo)%p
        if i<len(mask):
            mask[i::p]=bytes((len(mask)-i+p-1)//p)
    return mask


def run(path):
    _,present=bank(False)
    for l in (HERE/'r07_mixed_reuse.tsv').read_text().splitlines():
        if l and l[0]!='#':
            c,k,*_=map(int,l.split());present.add((c,k))
    targets={(c,k):c<<k for c in (3,5) for k in range((H//c).bit_length(),723) if (c,k) not in present}
    probable=probable_filter()
    with path.open('w') as f:
        f.write('# c k m a w t\n')
        while targets:
            largest=max(targets.values());m=(largest.bit_length()+1)//2
            while ((1<<m)-1)**2<=largest:m+=1
            B=1<<m
            current={key:n for key,n in targets.items() if n>B*2**18}
            if not current:current={max(targets,key=targets.get):largest}
            initial=len(current)
            roots=[(p,pow(B,-1,p)) for p in SMALL]
            oddroots={key:[(p,(n+1)*r%p) for p,r in roots] for key,n in current.items()}
            checked, screened, newseeds, rows=0,0,0,0
            lo=1
            while current and lo<=2**18:
                hi=min(lo+BLOCK,2**18+1)
                seed=sieve_pair(lo,hi,roots)
                companion={ck:sieve_pair(lo,hi,oddroots[ck]) for ck in current}
                # Each tested seed must have at least one unsolved, locally
                # admissible target. Favor coefficients shared by several rows.
                bs=[i for i,ok in enumerate(seed) if ok]
                bs.sort(key=lambda i:-sum(mask[i] for mask in companion.values()))
                for i in bs:
                    valid=[ck for ck in current if companion[ck][i]]
                    if not valid:continue
                    b=lo+i;q=b*B-1;checked+=1
                    if not probable(q):continue
                    t=None
                    for ck in valid:
                        n=current[ck]-q
                        if n<=2:continue
                        screened+=1
                        if not probable(n):continue
                        w=sign_cert(n,1)
                        if w is None:continue
                        if t is None:
                            t=sign_cert(q,-1)
                            if t is None:break
                            newseeds+=1
                        a=(n-1)>>m;c,k=ck
                        f.write(f'{c} {k} {m} {a} {w} {t}\n')
                        del current[ck],targets[ck];rows+=1
                lo=hi
            print('m, targets, certified seeds, rows, seed tests, complement tests, last b:',
                  m,initial,newseeds,rows,checked,screened,lo-1,flush=True)
            if current:
                raise ValueError(('seed range exhausted',sorted(current)))


if __name__=='__main__':
    run(HERE/'r07_seed_reuse.tsv')
