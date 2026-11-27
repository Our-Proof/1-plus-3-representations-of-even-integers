"""Price the full low-q branch and two alternatives for the lower sieve on closed bands."""
from argparse import ArgumentParser
from r01_fused import D, Q, costs
from r01_jointcost import endpoint_guard
from r01_jointcost import certify
from r03_higher import low

def main():
    p=ArgumentParser()
    p.add_argument('edges',nargs='+',type=int)
    p.add_argument('--K',type=D,default=D('.269'))
    p.add_argument('--cuts',nargs='+',type=D,default=[D('.205'),D('.21')])
    p.add_argument('--levels',nargs='+',type=D,default=[D('.492')])
    p.add_argument('--step',type=D,default=D('.35'))
    p.add_argument('--a',type=D,default=D('.093'))
    p.add_argument('--first-levels',nargs='+',type=D,default=[D('.474'),D('.488')])
    p.add_argument('--first-step',type=D)
    p.add_argument('--monotone',action='store_true')
    p.add_argument('--local',action='store_true')
    p.add_argument('--dense',action='store_true')
    p.add_argument('--wide',action='store_true')
    p.add_argument('--signed',action='store_true')
    p.add_argument('--bonf',action='store_true')
    p.add_argument('--poly',action='store_true')
    args=p.parse_args()
    a=args.a
    for lo,hi in zip(args.edges,args.edges[1:]):
        S=D(lo); S1=D(hi)
        guard=endpoint_guard(lo,D('1e-8'))
        for cut,_,combined,_ in costs(S,S1,a,args.step,args.cuts,args.levels,apconst=args.K,
                                      monotone=args.monotone,local=args.local,dense=args.dense,wide=args.wide,signed=args.signed,bonf=args.bonf,poly=args.poly):
            print(lo,hi,'q',cut,combined,flush=True)
        for t in args.first_levels:
            tax=certify(S,S1,a=a,triangle=True,allcounts=True,step=args.first_step or args.step,t1=t,
                        lower_only=True,ap_constant=args.K,dense=args.dense,wide=args.wide,signed=args.signed,bonf=args.bonf,poly=args.poly)
            s=t/a
            rho=(1-2*(-S).exp())/2
            primary=rho*(1-guard)/a*(low(Q(s))-108*D('.000047127')*3/s*(2-s).exp())
            print(lo,hi,'first',t,sum(tax),primary-sum(tax)-D('1e-22'),flush=True)
if __name__=='__main__':
    main()
