"""Full q intervals using true prefix length and a certified AP-count majorant."""
from r01_exactcount import budget
from r01_adaptive import D,LN
if __name__=='__main__':
    L=D(1000); beta=D(3); t=D('.474'); a=D('.093')
    loss=ap=D(0)
    for j in range(93,225,6):
        u=D(j)/1000; v=u+D('.006')
        base=(D('.5')-t)*L-beta*L.ln()+LN-D('1e-24')
        m,r=budget(a*L,(t-u)*L,(D('.5')-v)*L-beta*L.ln(),True,step=D('.65'),guaranteed=base)
        qmass=(v/u).ln()+D('.00000200001')
        loss+=D('1.002000001')*qmass*m/(2*a)
        ap+=D('.213')*qmass*r/(2*D('.74'))
        print(v,m,r,loss,ap,flush=True)
