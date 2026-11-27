"""Cover logarithmic N-bands with one-sided mass and paired support bounds."""
from r01_adaptive import D, LN, bounds

def band(lo,hi,small,big,a,t,beta,upper):
    # log(q)=0 in the ordinary branch; in Aq it lies in [small L,big L].
    zlog=a*hi
    dlog=(t-small)*hi
    hlog=(D('.5')-big)*lo-beta*lo.ln()
    # hlog-actual(dlog-logT) has no q term.
    base=(D('.5')-t)*lo-beta*lo.ln()+LN-D('1e-24')
    assert D('.5')-t>=beta/lo
    assert upper or (t-small)*lo-LN>=a*lo
    assert D('.5')-big>beta/lo
    return sum(bounds(zlog,dlog,hlog,upper,step=D('.5'),guaranteed=base))

if __name__=='__main__':
    for t in [D('.46'),D('.474')]:
        worst=0
        for j in range(500,1000,10):
            lo=D(j);hi=lo+10
            val=band(lo,hi,D(0),D(0),D('.093'),t,D('3.4'),False)
            if val>worst:
                worst=val
                print('increasing upper record',j,j+10,t,worst,flush=True)
        print('full-band upper',t,worst,flush=True)
