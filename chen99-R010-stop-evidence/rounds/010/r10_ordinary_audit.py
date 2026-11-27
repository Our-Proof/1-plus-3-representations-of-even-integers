"""A separate whole-q bill from the full factorial state, using positive Abel prices."""
from decimal import Decimal as D
from pathlib import Path
from sys import argv,path
from r10_stopping import enclose,UNIT,up
from r01_qsum import price
from r04_ordinary import total
path.insert(0,str(Path(__file__).resolve().parents[1]/'009'))
from r10_subset import mask_params

def audit(S,E,step,tight=False,rich=False):
    a,b,c,d=D('.093'),D('.326'),D('.21'),D('.18')
    kwargs=dict(unlimited=True,mean_support=True,tight_guard=True,
                tight_gm=tight,unorm=D('.74130') if tight else D('.74'),rich_mean=rich)
    lower=enclose(S,E,step,False,**kwargs)
    print(S,E,'first lower',lower,flush=True)
    state,v=enclose(S,E,step,True,return_state=True,**kwargs)
    profile=[(1+v)/(4*a)+D(w)/UNIT for w in state]
    cuts=[d+(c-d)*i/24 for i in range(24)]
    cuts.extend(c+(b-c)*i/48 for i in range(49))
    cells=total(S,E,(mask_params(up(E),24),),True,boundaries=cuts,return_cells=True,
                a=a,b=b,tight_gm=tight,unorm=kwargs['unorm'])
    assert cells[0][0]==d and cells[-1][1]==b
    assert all(x[1]==y[0] for x,y in zip(cells,cells[1:]))
    subtotal=price(profile,a,d,S,step)
    choices=0
    for left,right,selberg,_ in cells:
        tree=price(profile,left,right,S,step)
        subtotal+=min(tree,selberg)
        choices+=tree<selberg
    pure=price(profile,a,b,S,step)
    upper=min(subtotal,pure)+D('1e-15')
    print(S,E,'all A_q upper',upper,'tree selected cells',choices,'gross',lower-upper,flush=True)

if __name__=='__main__':
    audit(*map(D,argv[1:4]),'--tight' in argv,'--rich' in argv)
