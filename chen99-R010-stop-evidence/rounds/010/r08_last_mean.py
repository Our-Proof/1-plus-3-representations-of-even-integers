"""Compute the number of distinct regular targets left by all necessary weak patterns."""
from pathlib import Path
from contextlib import redirect_stdout
from math import prod
from collections import Counter
import io,sys
from r08_classes import main,A,B
from r08_mask_certificate import count
Q=(7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89)
def run(forced,forbidden):
    patterns=[]
    with redirect_stdout(io.StringIO()):
        total,weak,positive,first,covered=main(forced,forbidden,patterns,quiet=True)
    genuine=0;points=set();templates=[]
    for d,F,margin in patterns:
        original={Q[j] for j in F}
        if original&set(forbidden):continue
        step=prod([2,3,5]+sorted(original))
        assert step==d
        excluded=set(Q)-original
        n=count(A,B,(d,),sorted(excluded))
        if not n:continue
        genuine+=n;templates.append((n,tuple(sorted(original)),margin))
        if n<=100:points.update(x for x in range(((A-1)//d+1)*d,B+1,d) if all(x%q for q in excluded))
    print('forced forbidden, distinct actual weak, weak masks; smallest positive',forced,forbidden,genuine,len(templates),positive)
    print('largest true weak',sorted(templates,reverse=True)[:6])
    return sorted(points) if genuine==len(points) else []
if __name__=='__main__':
    run(list(map(int,sys.argv[1].split(','))),list(map(int,sys.argv[2].split(','))))
