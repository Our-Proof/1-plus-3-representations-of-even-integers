"""Isolate the exact numerical large-sieve kernel allowance of a fixed-level fused quote."""
from argparse import ArgumentParser
from r01_fused import D,kernel,up
from r01_jointcost import endpoint_guard

def price(S,a,t,cut,step=D('.10'),nsub=8):
    q0=a*S;q1=cut*S
    rho=D('.5'); v=endpoint_guard(S,D('1e-8'))
    primary=rho*(1+v)/(2*a)
    harm=min(2/S**2,2*q0*(-q0/2).exp())+D('1e-28');scale=1/(1-(-q0).exp())
    total=D(0)
    for j in range(int(q0/step)+1,up(q1/step)+1):
        lo=max(q0,(j-1)*step);hi=min(q1,j*step)
        if hi<=lo:continue
        width=(hi-lo)/nsub
        for i in range(nsub):
            x=lo+i*width;y=x+width
            qm=(y/x).ln()*scale+D('1e-27')
            total+=primary*qm*kernel(t,x,y,S,a,True)
        total+=primary*harm*scale*kernel(t,hi,hi,S,a,True)
    return total

if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument('S',type=D);p.add_argument('cut',type=D)
    p.add_argument('combined',type=D)
    p.add_argument('--a',type=D,default=D('.093'))
    p.add_argument('--t',type=D,default=D('.492'))
    args=p.parse_args()
    K=price(args.S,args.a,args.t,args.cut)
    print('numerical BJS kernel',K,'remaining adaptive and AP',args.combined-K+D('1e-18'))
