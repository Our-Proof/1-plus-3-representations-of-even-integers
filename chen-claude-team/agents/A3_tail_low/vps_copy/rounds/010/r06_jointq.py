"""Choose an entire upper-sieve estimate independently on each large-q interval."""
from pathlib import Path
import sys
from decimal import Decimal as D
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'008'))
from r06_stopping import table,up,UNIT
from r04_ordinary import total

def tree_cell(S,lo,hi,step,state,guard,abel_qsum=False,a=D('.093')):
    a=D(a)
    assert up(hi*S/step)+2*up(a*S/step)<len(state)
    overall=((hi/lo).ln()+D('.25')*(lo*S)*(-lo*S/2).exp())/(1-(-lo*S).exp())
    result=(1+guard)*overall/(4*a)
    for j in range(int(lo*S/step)+1,up(hi*S/step)+1):
        left=max(lo*S,(j-1)*step);right=min(hi*S,j*step)
        if right<=left:continue
        mass=((right/left).ln()+D('.25')*left*(-left/2).exp())/(1-(-left).exp())
        result+=(mass+D('1e-33'))*D(state[j])/UNIT
    if abel_qsum:
        from r01_qsum import price
        result=min(result,price([(1+guard)/(4*a)+D(w)/UNIT for w in state],lo,hi,S,step))
    return result+D('1e-27')

def union_trees(S,a,b,profiles):
    """Choose an entire tree at every outer q tag; one Abel sum over the union."""
    low,high=a*S,b*S
    cuts={low,high}
    for step,state,guard in profiles:
        assert up(high/step)+2*up(low/step)<len(state)
        cuts.update(j*step for j in range(int(low/step)+1,up(high/step)) if low<j*step<high)
    cuts=sorted(cuts)
    value=err=previous=D(0)
    def delta(t):return D('.12')*t*(-t/2).exp()+D('1e-28')
    for left,right in zip(cuts,cuts[1:]):
        # A right endpoint is an upper tag even when q lies exactly on a cut.
        tagprice=min((1+v)/(4*a)+D(state[up(right/step)])/UNIT for step,state,v in profiles)
        now=tagprice/(1-(-left).exp())+D('1e-27')
        value+=now*(right/left).ln()
        err+=abs(now-previous)*delta(left)
        previous=now
    return value+err+previous*delta(high)+D('1e-20')

def choose(S,E,step,selberg_cells,factorial=False,return_state=False,mean_support=False,tight_guard=False,unlimited=False,abel_qsum=False,a=D('.093'),rich_mean=False,mean_legacy=False,unorm=D('.74'),tight_gm=False,tight_prefix=False):
    if factorial:
        from r10_stopping import enclose
        state,guard=enclose(S,E,step,True,unlimited=unlimited,return_state=True,mean_support=mean_support,tight_guard=tight_guard,a=a,rich_mean=rich_mean,mean_legacy=mean_legacy,unorm=unorm,tight_gm=tight_gm,tight_prefix=tight_prefix)
    else:
        assert S>=275  # the non-factorial implementation retains its fixed 1e-5 guard
        state,guard=table(S,E,a,step,True,True)
    result=D(0); raw=D(0); switched=0
    for l,h,sel,ts in selberg_cells:
        extra=tree_cell(S,l,h,step,state,guard,abel_qsum,a)
        result+=min(extra,sel)
        raw+=sel
        switched+=extra<sel
    prices=(result+D('1e-15'),raw,switched)
    return (*prices,state,guard) if return_state else prices

if __name__=='__main__':
    from argparse import ArgumentParser
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'009'))
    from r10_subset import mask_params
    p=ArgumentParser()
    p.add_argument('low',type=D);p.add_argument('hi',type=D);p.add_argument('--step',default=D('.25'),type=D)
    p.add_argument('--left',type=D,default=D('.21'))
    p.add_argument('--factorial',action='store_true')
    p.add_argument('--mean-support',action='store_true')
    p.add_argument('--rich-mean',action='store_true')
    p.add_argument('--mean-legacy',action='store_true')
    p.add_argument('--tight-norm',action='store_true')
    p.add_argument('--tight-gm',action='store_true')
    p.add_argument('--tight-prefix',action='store_true')
    p.add_argument('--tight-guard',action='store_true')
    p.add_argument('--unlimited',action='store_true')
    p.add_argument('--radius-neighbors',type=int,default=0)
    p.add_argument('--mask-counts',type=int,nargs='+',default=[])
    p.add_argument('--b',type=D,default=D('.326'))
    p.add_argument('--a',type=D,default=D('.093'))
    p.add_argument('--abel-qsum',action='store_true')
    p.add_argument('--tree-only',action='store_true')
    p.add_argument('--tree-steps',type=D,nargs='+',default=[])
    p.add_argument('--extra-state',action='append',default=[])
    p.add_argument('--external-only',action='store_true')
    p.add_argument('--export-profiles')
    args=p.parse_args()
    assert D('.090')<=args.a<args.left and D('.15')<=args.left<=D('.21')<args.b<=D(1)/3
    if args.a<D('.093'):assert args.tree_only or args.tree_steps or args.extra_state
    start=args.left;cut=D('.21');end=args.b
    bounds=[start+(cut-start)*i/24 for i in range(24)] if start<cut else []
    bounds.extend(cut+(end-cut)*i/48 for i in range(49))
    unorm=D('.74130') if args.tight_norm else D('.74')
    if args.tree_steps or args.extra_state or args.export_profiles:
        steps=[] if args.external_only else (args.tree_steps or [args.step])
        assert all(step>0 for step in steps)
        profiles=[]; external_lower=[]
        for step in steps:
            _,_,_,state,v=choose(args.low,args.hi,step,[],args.factorial,True,args.mean_support,args.tight_guard,args.unlimited,args.abel_qsum,args.a,args.rich_mean,args.mean_legacy,unorm,args.tight_gm,args.tight_prefix)
            profiles.append((step,state,v))
        if args.export_profiles:
            import json
            rows=[dict(S=str(args.low),E=str(args.hi),a=str(args.a),b=str(args.b),step=str(step),unit=UNIT,guard=str(v),state=state,lower=None) for step,state,v in profiles]
            target=Path(args.export_profiles);tmp=target.with_suffix(target.suffix+'.tmp')
            tmp.write_text(json.dumps(rows,separators=(',',':'))+'\n');tmp.replace(target)
        for file in args.extra_state:
            import json
            data=json.loads(Path(file).read_text())
            for row in data if isinstance(data,list) else [data]:
                assert tuple(D(row[k]) for k in ('S','E','a','b'))==(args.low,args.hi,args.a,args.b)
                unit=int(row['unit']);step=D(row['step']);guard=D(row['guard'])
                assert unit>0 and step>0 and guard>0
                raw=row['state'];assert len(raw)>up(args.b*args.low/step) and all(isinstance(w,int) and w>=0 for w in raw)
                state=[(w*UNIT+unit-1)//unit for w in raw]
                profiles.append((step,state,guard))
                if row.get('lower') is not None:external_lower.append(D(row['lower']))
        assert profiles
        full=union_trees(args.low,args.a,args.b,profiles)
        print('union-trees total A_q:',full+D('1e-15'),flush=True)
        if external_lower:print('external candidate lower:',max(external_lower),flush=True)
        sys.exit(0)
    if args.tree_only:
        _,_,_,state,v=choose(args.low,args.hi,args.step,[],args.factorial,True,args.mean_support,args.tight_guard,args.unlimited,args.abel_qsum,args.a,args.rich_mean,args.mean_legacy,unorm,args.tight_gm,args.tight_prefix)
        full=tree_cell(args.low,args.a,args.b,args.step,state,v,args.abel_qsum,args.a)
        print('tree-only total A_q:',full+D('1e-15'),flush=True)
        sys.exit(0)
    masks=tuple(mask_params(up(args.hi),n) for n in args.mask_counts) or (mask_params(325,24),)
    cells=total(args.low,args.hi,masks,True,boundaries=bounds,return_cells=True,radius_neighbors=args.radius_neighbors,b=args.b,a=args.a,unorm=unorm,tight_gm=(args.tight_gm or args.tight_prefix))
    assert cells and len(cells[0])==4
    chosen,old,count,state,v=choose(args.low,args.hi,args.step,cells,args.factorial,True,args.mean_support,args.tight_guard,args.unlimited,args.abel_qsum,args.a,args.rich_mean,args.mean_legacy,unorm,args.tight_gm,args.tight_prefix)
    rest=tree_cell(args.low,args.a,args.left,args.step,state,v,args.abel_qsum,args.a)
    pure_tree=tree_cell(args.low,args.a,args.b,args.step,state,v,args.abel_qsum,args.a)+D('1e-15')
    print('selected, Selberg-only, tree cells, total A_q:',chosen,old,count,min(chosen+rest,pure_tree),flush=True)
