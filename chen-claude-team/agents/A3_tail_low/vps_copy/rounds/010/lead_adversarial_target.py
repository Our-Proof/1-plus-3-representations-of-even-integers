"""Build and replay a point in the unresolved range defeating all small P2 anchors."""
from collections import Counter
from math import isqrt, prod
from pathlib import Path
import json
import sys

from lead_generic_crt import build, probable, verify

HERE=Path(__file__).resolve().parent
DEST=HERE/'lead_adversarial_target.json'

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

small_primes=tuple(p for p in range(2,4097) if prime(p))
anchors={p for p in small_primes if p>2}
anchors.update(p*q for p in small_primes if p>2 for q in small_primes
               if p<=q and p*q<=4096)
assert len(anchors)==1378
wheel=tuple(p for p in small_primes if p<=229)
modulus=prod(wheel)
reference=int((HERE/'r05_anchor_obstruction.txt').read_text().splitlines()[0].split()[1])
hard=sorted(a for a in anchors if all((reference-a)%p for p in wheel))


def check(target):
    verify(target)
    n=target['n']
    assert 2**315 <= n < 2**319 and n%modulus==reference%modulus
    counts=Counter()
    for a in anchors:
        m=n-a
        p=next((p for p in wheel if m%p==0),None)
        if p:
            assert p<m
            counts['divisor']+=1
        elif pow(2,m-1,m)!=1:
            counts['Fermat']+=1
        else:
            raise ValueError(('unexcluded fixed anchor',a))
    print('excluded all',len(anchors),'fixed anchors',counts,flush=True)


def generate():
    lower=1<<315
    n=lower+(reference-lower)%modulus
    trials=0
    while n<1<<319 and trials<10000:
        trials+=1
        if not any(probable(n-a) for a in hard) and all(pow(2,n-a-1,n-a)!=1 for a in hard):
            cert=build(n)
            check(cert)
            print('wheel bit length',modulus.bit_length(),'trials',trials,flush=True)
            return cert
        n+=modulus
    raise ValueError(('bounded search exhausted',trials))


def window(generate_witnesses):
    center=json.loads(DEST.read_text())['n']
    expected=range(center-24,center+25,2)
    path=HERE/'lead_adversarial_window.json'
    if generate_witnesses:
        partial=path.with_suffix('.partial.json')
        saved=json.loads(partial.read_text()) if partial.exists() else []
        if [c['n'] for c in saved] != list(expected)[:len(saved)]:
            raise ValueError('invalid saved window prefix')
        for cert in saved:
            verify(cert)
        certs=list(saved)
        for target in expected:
            if len(certs) and target<=certs[-1]['n']:
                continue
            cert=json.loads(DEST.read_text()) if target==center else build(target)
            verify(cert)
            certs.append(cert)
            tmp=partial.with_suffix('.tmp')
            tmp.write_text(json.dumps(certs,separators=(',',':'))+'\n')
            tmp.replace(partial)
        partial.replace(path)
    else:
        certs=json.loads(path.read_text())
        if [c['n'] for c in certs]!=list(expected):
            raise ValueError('window endpoints, order or count')
        for cert in certs:
            verify(cert)
    print('certified consecutive even targets',len(expected),'center',center,flush=True)


if __name__=='__main__':
    if '--window' in sys.argv:
        window('--generate' in sys.argv)
    elif '--generate' in sys.argv:
        proof=generate()
        tmp=DEST.with_suffix('.tmp')
        tmp.write_text(json.dumps(proof,separators=(',',':'))+'\n')
        tmp.replace(DEST)
    else:
        check(json.loads(DEST.read_text()))
