"""Use the 4.02e18 polynomial on any newly feasible true target residues."""
from r08_layers_audit import read,FOUR
from r08_scale_masks import load,bins
import sys

def main(A,B):
    p=load(read('r08-layer402.json'))
    low={tuple(int(q) for q in name.split(',') if int(q)):int(v) for file in ['r08-lower402.json','r08-pairs402.json'] for name,v in read(file).items()}
    from r08_layers_audit import D
    if (D/'r08-extra402.json').exists():
        low.update({tuple(map(int,key.split(','))):int(v) for key,v in read('r08-extra402.json').items()})
    count,rows=bins(p,A,B)
    result=[]
    for group,upper in rows.items():
        eligible=set(group)-{0}
        lower=max(v for mask,v in low.items() if set(mask)<=eligible)
        result.append((lower-(upper+999999)//1000000-FOUR,group))
    print('target domain, masks, groups, smallest margin and its group',A,B,count,len(rows),min(result))
if __name__=='__main__':main(*map(int,sys.argv[1:]))
