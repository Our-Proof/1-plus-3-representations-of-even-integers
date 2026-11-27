"""Whole consecutive bands, including every zero-support conductor."""
from pathlib import Path
from csv import DictReader
import sys
HERE=Path(__file__).resolve().parent
FEE={200000000:166709650900194,250000000:79685433257697,300000000:30995031907424}
budgets={0:266187693986590,**{q:266187693986590-f for q,f in FEE.items()},
         'F149+300m':122931339234871-FEE[300000000],
         'F149+250m':122931339234871-FEE[250000000]}
def billing(path):
    a,b=map(int,path.stem.split('_')[-2:])
    with path.open() as f:rs=[(int(r['h']),int(r['all_masks_cost'])) for r in DictReader(f,delimiter='\t')]
    print(a,b,'total modes',len(rs),'all-mask cost',sum(x for _,x in rs))
    for label,budget in budgets.items():
        prefix=0;accepted=0
        for h,u in rs:
            if prefix+u>budget:break
            prefix+=u;accepted+=1
        else:h=b+1;u=0
        print(label,h-1,accepted,prefix,budget-prefix,h if u else '-',u,flush=True)
if __name__=='__main__':
    for filename in sys.argv[1:]:billing(Path(filename))
