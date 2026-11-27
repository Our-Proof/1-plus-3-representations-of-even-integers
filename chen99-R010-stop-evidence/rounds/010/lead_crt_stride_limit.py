"""Exact CRT obstruction to any fixed finite small-factor search window."""
from math import prod
from lead_generic_crt import build, verify
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
P = (3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59)
J = 88


def example():
    b = 1 << J
    x, step = 0, 2
    tests = []
    for (h,e,s), prime in zip(((h,e,s) for h in range(4)
                              for e in (-1,1) for s in (-1,1)), P, strict=True):
        residue = e-h*b if s==1 else e+(h+1)*b
        x += step*((residue-x)*pow(step,-1,prime)%prime)
        step *= prime
        tests.append((h,e,s,prime))
    assert step==2*prod(P)
    x += max(0,(b//3-x+step-1)//step)*step
    assert b//3<=x<=2*b//3
    n=(1 << (4*(J-9)-1))+x
    assert n%2==0 and (n.bit_length()//2+2)//2+8==J
    for h,e,s,prime in tests:
        candidate=h*b+(s*(n-e))%b
        assert prime<candidate and candidate%prime==0
    return n


if __name__=='__main__':
    import sys
    n=example()
    out=HERE/'lead_crt_stride_limit.json'
    if '--generate' in sys.argv:
        data=build(n)
        verify(data)
        tmp=out.with_suffix('.tmp')
        tmp.write_text(json.dumps(data,separators=(',',':'))+'\n')
        tmp.replace(out)
    else:
        data=json.loads(out.read_text())
        assert n==data['n']
        verify(data)
    print('all 16 initial multipliers composite; valid multiplier at stride',data['r']//(1<<J))
