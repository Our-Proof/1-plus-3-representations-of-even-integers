"""A pair of rigorous uniform terms per full log-N band using scaled prime labels."""
from r01_packed import budget
from r01_adaptive import D,LN

def certify(lo,hi,a=D('.093'),c=D('.22'),step=D('.5')):
    t=D('.474')
    vals=[]
    for upper,beta in ((False,D(3)),(True,D('2.1'))):
        h=lo/2-beta*lo.ln()
        base=(D('.5')-t)*lo-beta*lo.ln()+LN-D('1e-24')
        assert D('.5')-t>beta/lo
        qrange=(a*lo,c*lo) if upper else None
        m,r=budget(a*lo,t*lo,h,upper,step=step,guaranteed=base,qrange=qrange,L=lo,
                   scale_band=(lo,hi,beta))
        if upper:
            loss=m*(1+2/lo)*D('1.000000001')/(2*a)
            ap=r*D('1.675')*lo**(2-beta)/(2*D('.74'))
        else:
            loss=m*D('1.000000001')/a
            ap=r*D('1.675')*lo**(2-beta)/D('.74')
        vals.extend((m,loss,ap))
    return vals

if __name__=='__main__':
    from argparse import ArgumentParser
    parser=ArgumentParser()
    parser.add_argument('endpoints',nargs='+',type=int)
    args=parser.parse_args()
    for lo,hi in zip(args.endpoints,args.endpoints[1:]):
        vals=certify(D(lo),D(hi))
        print(lo,hi,*vals,'total',vals[1]+vals[2]+vals[4]+vals[5],flush=True)
