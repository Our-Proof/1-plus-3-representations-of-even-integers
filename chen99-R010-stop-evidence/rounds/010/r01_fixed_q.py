"""Fixed large Rosser upper weights, with finite medium menus and Abel's formula."""
from argparse import ArgumentParser
from r01_nested import D,upper_table,abel_q_price

def cost(s,e,step):
    a,c=D('.093'),D('.21')
    profile=upper_table(s,e,a,D('.492'),step,True,D('.269'),True,True,True,True,True,False)
    return abel_q_price(profile,a,c,s,step)

if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('edges',nargs='+',type=D)
    parser.add_argument('--step',type=D,default=D('.17'))
    args=parser.parse_args()
    for s,e in zip(args.edges,args.edges[1:]):
        print(s,e,cost(s,e,args.step),flush=True)
