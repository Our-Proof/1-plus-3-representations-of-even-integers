"""Enumerate necessary shift patterns for exceptional multiples of 210 near 4e18."""
import csv
from collections import Counter
from math import gcd
from pathlib import Path

from r09_gap210 import omega_table

ANCHOR=1331
GAP=1476
LIMIT=30001
MAX_INDEX=5000
FIRST_1368=4105079953458040849


def gap_data():
    table=Path(__file__).with_name('r09_first1330.tsv')
    with table.open() as f:
        rows=list(csv.DictReader(f,delimiter='\t'))
    assert [int(row['gap']) for row in rows]==list(range(1330,GAP+1,2))
    assert all(row['first_status']=='F' for row in rows)
    # Every sub-1330 even gap is allowed as a conservative relaxation.
    # Auxiliary prime starts are at most N-1331 < FIRST_1368.
    observed=set(range(2,1330,2))
    observed.update(int(row['gap']) for row in rows if int(row['start_prime'])<FIRST_1368)
    offsets=sorted(g-ANCHOR for g in observed if g>=1330 and gcd(g-ANCHOR,210)==1)
    assert offsets==[-1,1,11,13,17,19,23,29,31,43,59,61,67,79]
    return observed,offsets


def supports_prime_chain(positions,observed):
    # Candidate prime N-d has a predecessor with a larger offset.
    reachable=[ANCHOR]
    for d in positions:
        if d<=ANCHOR:
            continue
        distance=d-reachable[-1]
        if distance>GAP:
            break
        if distance<1330:
            reachable.append(d)
            continue
        for prev in reversed(reachable):
            if d-prev>GAP:
                break
            if d-prev in observed:
                reachable.append(d)
                break
    # Crossing beyond LIMIT from a real prime requires a final vertex this far.
    return reachable[-1]>=LIMIT+2-GAP


def main():
    observed,offsets=gap_data()
    omega=omega_table(MAX_INDEX*210+LIMIT)
    base=[d for d in range(3,LIMIT+1,2) if gcd(d,210)==1 and omega[d]>=3]
    assert [d for d in base if d<=GAP+1]==[ANCHOR]
    all_choices=(1<<len(offsets))-1
    choices={}
    pair_rows={}
    for k in range(1,MAX_INDEX+1):
        if omega[ANCHOR+210*k]<3:
            continue
        mask=sum(1<<i for i,e in enumerate(offsets) if omega[210*k-e]>=3)
        if not mask:
            continue
        rows=[d for d in base if omega[d+210*k]>=3]
        if supports_prime_chain(rows,observed):
            choices[k]=mask
            pair_rows[k]=rows

    counts=Counter()
    minimum={}
    def visit(points,suffix_rows,suffix_choices,candidates):
        size=len(points)
        counts[size]+=1
        if size not in minimum or points[-1]<minimum[size][-1]:
            minimum[size]=points
        for i,k in enumerate(candidates):
            new_choices=[mask & choices[k-x] for mask,x in zip(suffix_choices,points)]
            if not all(new_choices):
                continue
            new_rows=[]
            for rows,x in zip(suffix_rows,points):
                distance=k-x
                filtered=(pair_rows[distance] if rows is base else
                          [d for d in rows if omega[d+210*distance]>=3])
                if not supports_prime_chain(filtered,observed):
                    break
                new_rows.append(filtered)
            if len(new_rows)<size:
                continue
            later=[y for y in candidates[i+1:] if y-k in choices]
            visit(points+(k,),new_rows+[base],new_choices+[all_choices],later)
    visit((0,),[base],[all_choices],sorted(choices))
    print('right endpoint offsets:',offsets)
    print('normalized patterns:',dict(counts))
    print('minimum spans:',minimum)
    assert [minimum[j][-1] for j in sorted(minimum)]==[0,104,517,1452,2541,4598]
    assert max(counts)==6


if __name__=='__main__':
    main()
