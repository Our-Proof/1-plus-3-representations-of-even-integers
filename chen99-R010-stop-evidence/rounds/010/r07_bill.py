"""Combine disjoint high and intermediate signed bills with the four paid modes."""
from pathlib import Path
HERE=Path(__file__).resolve().parent

def rows(file):
    return [list(map(int,s.split())) for s in (HERE/file).read_text().splitlines()[1:]]

def checks():
    high={lo:cost for lo,pairs,cost in rows('r07_high_rough.tsv')}
    mid=rows('r07_transition_rough.tsv')
    midcost=sum(r[4] for r in mid)
    budget=266187693986590
    print('transition',midcost,'masks worsened',sum(r[5] for r in mid))
    assert midcost==90868628707398
    spent=midcost+high[250000000]
    for a,z,b in [(5001,6500,5075),(100001,112000,102500),(1000001,1100000,1010000)]:
        freqs=rows(f'r02_refined_{a}_{z}.tsv')
        cost=sum(row[3] for row in freqs if row[0]<=b)
        spent+=cost
        print(a,b,cost)
    print('empty remainder',budget-spent)
    print('nonempty min149 remainder',122931339234871-high[300000000]-midcost)
    assert budget-spent>=25028276701242
    assert 122931339234871-high[300000000]-midcost==1067678620049
if __name__=='__main__':checks()
