"""One upper Selberg radius per q cell, with its absolute discrepancy and main term."""
from pathlib import Path
from decimal import Decimal as D,getcontext
from math import exp
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'008'))
from r04_300 import coefficient
getcontext().prec=45
E=D('1.781073');U=D('.74')

def total(low,high,subsets=(),soft=False,boundaries=None,return_cells=False,radius_neighbors=0,b=D('.326'),a=D('.093'),unorm=D('.74'),tight_gm=False):
    S,H=map(D,(low,high)); a,b,c=map(D,(a,b,'.21'))
    assert D('.093')<=a<c<b<=D(1)/3 and D('.74')<=unorm<=D('.74130')
    if boundaries is not None:
        c=min(c,D(boundaries[0]))
        assert c>=D('.15')
    if tight_gm:assert soft and 200<=S<=H<=275
    guard=D('1e-10'); levels=[D(i)/2000 for i in range(950,990)]
    widths=48;steps=32
    inc=(b-c)/widths
    trunc=a*S; per=D('.25')*c*S*(-c*S/2).exp()
    factor=1/(1-(-c*S).exp())
    def moment(w,v):
        return min([coefficient(S,H,w,v,a)]+[coefficient(S,H,w,v,a,s) for s in subsets])
    guide=(.85,.78,.75,.67,.45,.34) if subsets else (1.67,.98,.80,.67,.45,.34)
    nodes=(.079,.09,.10,.11,.125,.14)
    def rough(w):
        for i in range(1,len(nodes)):
            if w<=nodes[i]:
                return guide[i-1]+(guide[i]-guide[i-1])*(w-nodes[i-1])/(nodes[i]-nodes[i-1])
        return guide[-1]
    def price(ts):
        if tight_gm:
            c0=D('.861') if S>=240 else D('.766')
            intercept=D('.268750001')-c0/H
            return min(max(D('.250001'),intercept+D('1e-30')),max(D('.016'),intercept+D('.5375')*(ts-D('.5'))))
        return max(D('.016'),D('.269')+D('.5375')*(ts-D('.5'))) if soft else D('.269')
    def denominator(w):
        # The effective radius depends on the present q-cell.
        gain=D('1.27036283')-D(17)/D('.757')*(-w*S/3).exp()
        correction=D(0)
        if w>a:
            correction=(w+D('1.544')/S)*(w/a).ln()-w+a
        tail=D('.25')*trunc*(-trunc/2).exp()*(max(0,w-a)+D('1.544')/S)
        return w+gain/H-(1+guard)*(correction+tail)
    if boundaries is None:
        boundaries=[c+i*inc for i in range(widths+1)]
    else:
        boundaries=[D(w) for w in boundaries]
    assert c<=boundaries[0]<boundaries[-1]<=b
    result=D(0);selected=[];paid=[]
    for x,y in zip(boundaries,boundaries[1:]):
        assert x<y
        inc=y-x
        mass=[((x+(k+1)*inc/steps)/(x+k*inc/steps)).ln()+per for k in range(steps)]
        # Radius selection is arbitrary. Use coarse estimates only to limit recomputation.
        def approximate(ts):
            w=(ts-y)/2;v=(ts-x)/2
            C=rough(float(w)); z=float(denominator(w))
            return float(E)/(4*z)+float(price(ts))/(2*float(unorm))*exp(float((ts-D('.5'))*S))*C/(z*z)
        def eligible(ts):
            w=(ts-y)/2;v=(ts-x)/2
            return w*S>=20 and v<2*a and D('1.27036283')-D(17)/D('.757')*(-w*S/3).exp()>0
        candidates=[ts for ts in levels if eligible(ts)]
        if not candidates:
            assert return_cells, 'No permissible Selberg radius on this interval'
            paid.append((x,y,D('Infinity'),None));continue
        nominated=min(candidates,key=approximate)
        index=levels.index(nominated)
        def exact(ts):
            w=(ts-y)/2;v=(ts-x)/2
            if not eligible(ts):return D('Infinity')
            C=moment(w,v)
            cap=price(ts)/(2*unorm)*((ts-D('.5'))*S).exp()*C
            cell=D(0)
            for k,m in enumerate(mass):
                wsmall=(ts-(x+(k+1)*inc/steps))/2
                den=denominator(wsmall)
                assert den>0
                cell+=factor*m*(E/(4*den)+cap/den**2)
            return cell
        cell,ts=min((exact(level),level) for level in levels[max(0,index-radius_neighbors):index+radius_neighbors+1])
        assert cell.is_finite()
        result+=cell
        paid.append((x,y,cell+D('1e-18'),ts))
        selected.append(ts)
    if return_cells:
        return paid
    return result+D('1e-14'),min(selected),max(selected)

if __name__=='__main__':
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'009'))
    from r10_subset import mask_params
    masks=(mask_params(325,24),)
    for s,cap in ((300,'1.831988259'),(305,'1.830636688'),(310,'1.829386414'),(315,'1.828162521')):
        price,lowest,highest=total(s,s+5,masks,True)
        assert price<D(cap)
        print(s,s+5,price,lowest,highest,flush=True)
