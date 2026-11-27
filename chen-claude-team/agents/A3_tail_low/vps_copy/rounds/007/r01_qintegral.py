"""Integrate q and the large Rosser divisors together, preserving their joint support."""
from r01_packed import budget
from r01_adaptive import D
if __name__=='__main__':
    from argparse import ArgumentParser
    parser=ArgumentParser()
    parser.add_argument('--trapezoid',action='store_true')
    parser.add_argument('--log-point',type=int,choices=(500,1000),default=1000)
    args=parser.parse_args()
    L=D(args.log_point); a=D('.093'); t=D('.474')
    betas=('2.1','2.3','1.9') if args.trapezoid else ('3','2.7')
    for beta in map(D,betas):
        cuts=('.22','.20','.18') if args.trapezoid else ('.15','.18','.20','.22','.25','.304')
        for c in map(D,cuts):
            m,r=budget(a*L,t*L,L/2-beta*L.ln(),True,step=D('.5'),qrange=(a*L,c*L),L=L)
            factor=D('1.002000001') if L==1000 else D('1.004002')
            eta=m*factor/(2*a)
            coef=D('1.675')/L if args.trapezoid else D('.213')
            ap=r*coef*L**(3-beta)/(2*D('.74'))
            print(beta,c,eta,ap,flush=True)
