"""Generate several complete ordinary-tree states, reusing fixed finite inputs."""
from argparse import ArgumentParser
from pathlib import Path
from decimal import Decimal as D
from sys import path
path.insert(0,str(Path(__file__).resolve().parents[1]/'009'))
import r01_Tchoice as R

if __name__=='__main__':
    p=ArgumentParser();p.add_argument('edges',nargs='+',type=D)
    p.add_argument('--cut',type=int,default=750000);p.add_argument('--new-T500',action='store_true');p.add_argument('--step',type=D,default=D('.25'));p.add_argument('--full',action='store_true');p.add_argument('--terminal',action='store_true');p.add_argument('--with-terminal',action='store_true')
    p.add_argument('--a',type=D,default=D('.093'));p.add_argument('--b',type=D,default=D('.326'));p.add_argument('--prefix-gm',action='store_true');p.add_argument('--effective-log',action='store_true');p.add_argument('--small-selberg',action='store_true');p.add_argument('--extra-levels',action='store_true');p.add_argument('--refined-T',action='store_true');p.add_argument('--refund',action='store_true');p.add_argument('--legacy-gm',action='store_true');p.add_argument('--descending',action='store_true');args=p.parse_args()
    assert len(args.edges)>=2
    R.configure(args.cut);R.NEW_T500=args.new_T500;R.TIGHTGM=not args.legacy_gm;R.REFINED_T=args.refined_T;R.REFUND=args.refund;R.EXTRA_LEVELS=args.extra_levels;R.SMALL_SELB=args.small_selberg;R.PREFIX_GM=args.prefix_gm;R.EFFECTIVE_LOG=args.effective_log;R.A=args.a;R.BEND=args.b;R.install(True)
    base=Path(__file__).resolve().parent
    boxes=list(zip(args.edges,args.edges[1:]))
    if args.descending:boxes.reverse()
    for s,e in boxes:
        assert s<e
        suffix='legacy' if args.legacy_gm else 'tight'
        if args.refined_T:suffix+='_refined'
        if args.refund:suffix+='_refund'
        if args.extra_levels:suffix+='_extra'
        if args.small_selberg:suffix+='_smallselb'
        if args.prefix_gm:suffix+='_prefixgm'
        if args.effective_log:suffix+='_efflog'
        if args.a!=D('.093'):suffix+='_a'+str(args.a).replace('.', 'p')
        if args.step!=D('.25'):suffix+=f'_step{str(args.step).replace(chr(46),chr(112))}'
        if args.new_T500:suffix+='_newT500'
        kind='terminal' if args.terminal else 'state'
        output=base/f'r01_T{args.cut//1000}_{kind}_{s}_{e}_{suffix}.json'
        print('closed box',s,e,'output',output.name,flush=True)
        if args.terminal:R.terminals(s,e,args.step,output)
        else:
            terminal=base/f'r01_T{args.cut//1000}_terminal_{s}_{e}_{suffix}.json' if args.with_terminal else None
            R.stop(s,e,args.step,args.full,output,terminal)
