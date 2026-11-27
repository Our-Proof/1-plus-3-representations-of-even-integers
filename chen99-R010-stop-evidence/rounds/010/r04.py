"""Dirichlet-GRH exterior cost on closed logarithmic boxes, with both conductor cuts."""
from decimal import Decimal as D
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / '008'))
from r04_300 import required
from r06_midconductors import fees
# Resolve the matching middle-conductor modules at startup, not after a
# lengthy rectangle computation; this prevents mixed in-process revisions.
from r06_midabel import total as mid_total

def exterior(low, high, ordinary_level, switch_level):
    left, right = ('.170', '.230') if low < 310 else ('.160', '.225')
    middle = sum(fees(low, high, switch_level, left, right, short_length=True))
    return required(low, high, ordinary_level, switch_level, middle)

if __name__ == '__main__':
    shared_gross = D('3.12974194363')
    cases = (
        (325,330,'.434','3.029430229','.098470636','.00184107'),
        (330,340,'.436','3.025082336','.104531078','.00012852'),
        (340,350,'.438','3.015905247','.102080194','.01175650'),
    )
    for low, high, level, cap, ordinary, margin in cases:
        cost = exterior(low, high, '.485', level)
        assert cost + D('1e-15') < D(cap)
        assert shared_gross - D(ordinary) - D(cap) > D(margin)

def tune_cuts(low,high,level,pair=None,width='.001',low_scale=D(1),use_sperner=False,middle_bound=None,low_outer_bound=None,mid_abel=False,candidate_pairs=None,b='.326',new_low_lee=False,mask_shell=False,outer_colour=False,a='.093',high_outer_bound=None,merged_colours=False,mid_geometry=False,jensen_colours=False,reduce_high2=False,adaptive_layers=False,wheel_moments=False):
    from r04_450_bands import rectangle
    from r04_425 import cancelled_head,third_ratio,coefficient_pair
    s=D(low); t=D(level); z=D(2).ln()
    original=(D('.170'),D('.230')) if s<310 else (D('.160'),D('.225'))
    v=[]
    head=cancelled_head;third=third_ratio
    if use_sperner:
        head=lambda x,y,z:coefficient_pair(x,y,z,True,mask_shell,outer_colour,high_outer_bound is not None,wheel_moments)[0]
        third=lambda x,y,z:coefficient_pair(x,y,z,True,mask_shell,outer_colour,high_outer_bound is not None,wheel_moments)[1]
    geometry=[] if mid_geometry else None
    rectangle(s,D(high),t,D(a),D(b),head,True,third,v,width,new_low_lee=new_low_lee,medium_geometry=geometry,adaptive_layers=adaptive_layers)
    old2=sum(x[1] for x in v); old4=sum(x[3] for x in v); old5=sum(x[4] for x in v)
    if reduce_high2: assert high_outer_bound is not None and mask_shell and use_sperner
    def outer(x):
        return 1+3*x/2+3*x*x/8+x**3/48
    def high_four(k,bound=None):
        x=k*s; g=D(4)/9
        six=7+g*(x+z)
        ratio=(-5*z/9).exp()*(1+g*z/(six-g*z))**D('3.5')
        outer_price=outer(t*s-x) if bound is None else bound((t-k)*D(high))/D('2.05')
        return outer_price*six**D('3.5')*(-5*x/9).exp()/(1-ratio)
    def low_five(k, bound=None):
        x=k*s; y=x-8*z
        # For the two conductor ranges, use upper-end complement caps;
        # the remaining polynomial times its decaying exponential is monotone.
        first,second=(outer(t*s-y),outer(t*s)) if bound is None else (bound((t-k)*D(high)+8*z)/D('2.05'),bound(t*D(high))/D('2.05'))
        return ((first*(1+x+x*x/8)+second*(1+y+y*y/8)/256)*x.exp())
    def paid(left,right):
        options={}
        if geometry is not None:options['geometry']=geometry
        if jensen_colours:options['jensen_colours']=True
        middle=sum(fees(low,high,level,left,right,short_length=True,width=width,outer_bound=middle_bound,b=b,a=a,merged_colours=merged_colours,**options))
        if mid_abel:
            middle=min(middle,mid_total(s,D(high),t,left,right,D(width),b=D(b),a=D(a),outer_fn=middle_bound,merged_colours=merged_colours,**options))
        iv=old4*high_four(right,high_outer_bound)/high_four(original[1])
        v=low_scale*old5*low_five(left,low_outer_bound)/low_five(original[0])
        factor=D('.30453') if middle_bound is not None else D(1)
        second=old2*high_outer_bound((t-right)*D(high))/(D('2.05')*outer((t-D('.185'))*s)) if reduce_high2 else D(0)
        return middle+second+(factor if high_outer_bound is None else D(1))*iv+(factor if low_outer_bound is None else D(1))*v
    best=(paid(*original),*original)
    upper_grid=range(206,243,3) if middle_bound is not None else range(199,226,2)
    options=candidate_pairs if candidate_pairs is not None else (pair,) if pair else ((D(i)/1000,D(j)/1000) for i in range(155,186,3) for j in upper_grid)
    for left,right in options:
        left,right=map(D,(left,right))
        assert left<=D('.213') and right>=D('.185')
        best=min(best,(paid(left,right),left,right))
    fixed=sum(row[j] for row in v for j in ((0,2,5) if reduce_high2 else (0,1,2,5)))
    return best,paid(*original),fixed

def wheel_ratio(delayed=False):
    from r06_outer import certificate, den, smalls
    v=D(58)
    derivatives=(
        lambda x: 1+3*x+3*x*x/2+x**3/6,
        lambda x: 3+3*x+x*x/2,
        lambda x: 3+x,
        lambda x: 1,
    )
    if delayed:
        d=D('2.06')
        numerators=(
            lambda x:1+3*den*(x-d)+D('1.5')*den**2*(x-2*d)**2+den**3*(x-3*d)**3/6,
            lambda x:3*den+3*den**2*(x-2*d)+den**3*(x-3*d)**2/2,
            lambda x:3*den**2+den**3*(x-3*d),
            lambda x:den**3,
        )
    threshold=D('.316') if delayed else D('.401')
    for j,f in enumerate(derivatives):
        value=certificate()*sum(weight*(numerators[j](v-log_g) if delayed else f(den*(v-log_g))*den**j) for log_g,weight in smalls())
        bound=D('2.05')*D('.5')**j*f(v/2)
        assert value+D('1e-20')<threshold*bound
    return threshold

def wheel_rectangles(low,high,level):
    assert low>=300 and (D(level)-D('.230'))*low>=58
    chosen,original,unchanged=tune_cuts(low,high,level)
    return unchanged+wheel_ratio()*chosen[0]+D('1e-16')
