"""Optimize the medium tree independently below each retained prefix of a locally stopped large tree."""
from r01_nested import D,quote
from r10_stopping import enclose
from argparse import ArgumentParser

def result(s,e,step):
    a=D('.093')
    totals=[]
    for upper in (False,True):
        value=enclose(s,e,step,upper,True,lambda b,direction:quote(s,e,a,step,upper,b,direction,True))
        totals.append(value)
        print('upper' if upper else 'lower',value,flush=True)
    print('difference',totals[0]-totals[1],flush=True)

if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('left',type=D);parser.add_argument('right',type=D)
    parser.add_argument('--step',type=D,default=D('.25'))
    a=parser.parse_args();result(a.left,a.right,a.step)
