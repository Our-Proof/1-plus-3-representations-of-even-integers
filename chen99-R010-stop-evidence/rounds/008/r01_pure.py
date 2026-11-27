"""Price only the finite signed medium replacement and the corresponding AP remainder."""
from argparse import ArgumentParser
from r01_fused import D,up
from r01_reverse import upper_table
from r01_jointcost import certify

def costs(S,S1,a,c,t1,t2,step,bonf=False,poly=False):
    profile=upper_table(S,S1,a,t2,step,True,D('.269'),True,True,True,True,bonf,poly)
    lo=a*S;hi=c*S
    harm=min(2/S**2,2*lo*(-lo/2).exp())+D('1e-28')
    scale=1/(1-(-lo).exp())
    cost=D(0)
    for j in range(int(lo/step)+1,up(hi/step)+1):
        left=max(lo,(j-1)*step);right=min(hi,j*step)
        if right<=left:continue
        mass=((right/left).ln()+harm)*scale+D('1e-27')
        cost+=profile[j]*mass
    yield 'small q extra',cost+D('1e-20')
    low=certify(S,S1,a=a,triangle=True,allcounts=True,step=step,t1=t1,lower_only=True,
                ap_constant=D('.269'),dense=True,wide=True,signed=True,bonf=bonf,poly=poly)
    yield 'first extra',sum(low)+D('1e-20')

if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument('S',type=D);p.add_argument('S1',type=D)
    p.add_argument('--a',type=D,default=D('.093'));p.add_argument('--c',type=D,default=D('.21'))
    p.add_argument('--t1',type=D,default=D('.496'));p.add_argument('--t2',type=D,default=D('.492'))
    p.add_argument('--step',type=D,default=D('.10'))
    p.add_argument('--bonf',action='store_true');p.add_argument('--poly',action='store_true')
    x=p.parse_args()
    for key,value in costs(x.S,x.S1,x.a,x.c,x.t1,x.t2,x.step,x.bonf,x.poly):
        print(x.S,x.S1,key,value,flush=True)
