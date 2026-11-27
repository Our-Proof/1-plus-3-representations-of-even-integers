"""Per-W-layer conductor cut selection with one complete cost vector per layer."""
from decimal import Decimal as D
from math import factorial
from r04 import tune_cuts
from r04_450_bands import rectangle, ln2, U
from r04_425 import coefficient_pair
from r04_complement import complement
from r06_midvectors import middle_vectors


def total(low,high,level,width,b='.326',a='.093',pairs=None,low_scale='.17635',adaptive_layers=True,low_floor=32,wheel_moments=False,dynamic_fifth=False,layer_lee=False,weighted_lee=False,tight_risk=False,split_middle=False,split_primes=(3,5,7,11,13),grouped_middle=False,group_pairs=((3,5),(3,7),(5,7))):
    S,E,t,delta,b,a,inner=map(D,(low,high,level,width,b,a,low_scale));ell=(1+delta).ln()
    assert 220<=S<=E<=300 and D('.001')<=delta<=D('.015') and (delta<=D('.01') or E<=230)
    if pairs is None:
        pairs=[(D(i)/1000,D(j)/1000) for i in (165,170,175,180,185) for j in (205,210,215,220,225,230,235,240)]
    pairs=set(tuple(map(D,pair)) for pair in pairs)|{(D('.170'),D('.230'))}
    risk_floor=min(k1 for k0,k1 in pairs) if tight_risk else None
    vals=[];layers=[]
    head=lambda s,e,t:coefficient_pair(s,e,t,True,True,True,True,wheel_moments,risk_floor)[0]
    third=lambda s,e,t:coefficient_pair(s,e,t,True,True,True,True,wheel_moments,risk_floor)[1]
    rectangle(S,E,t,a,b,head,True,third,vals,delta,new_low_lee=True,layer_diagnostic=layers,adaptive_layers=adaptive_layers)
    fixed=sum(row[j] for row in vals for j in (0,2,5))
    c=complement(S,E,t,merged_colours=True); cc=complement(S,E,t,D(2).ln(),merged_colours=True)
    if split_middle or grouped_middle:
        from itertools import combinations
        excludes=set(split_primes) if split_middle else set()
        if grouped_middle:
            for group in group_pairs:
                excludes.update(group)
                for k in range(1,len(group)+1):excludes.update(tuple(sorted(x)) for x in combinations(group,k))
        excluded_outer={p:complement(S,E,t,merged_colours=True,exclude_prime=p) for p in excludes}
    if split_middle:
        from r06_midmask import middle_vectors_split
    if grouped_middle:
        from r06_midgroup import middle_vectors_grouped
    g=D(4)/9; h=t*S; u=g*(h+ln2)+8
    gamma=(delta+(-b*S).exp()).sqrt()+D('1e-30')
    up=(1+delta)*S**2/U
    basic=up*delta.sqrt()/S*D('.60')
    coeff2=basic/D(factorial(8)).sqrt()*6*(u+g*ln2)**5/(5*g*ln2)
    coeff4=2*basic/D(factorial(7)).sqrt()*3*2**g*gamma
    geom_norm=(D('.335')/D('1.015' if S<225 else '1.014')).sqrt()*delta.sqrt()/S*(1+delta)/(1-2*(-S).exp())
    medium_scale=(1+delta)*E**2/U
    candidates=[]
    for k0,k1 in sorted(pairs):
        assert k0<=D('.185')<=k1 and k0*S-8*ln2>D(low_floor)
        # Both high terms use the same frozen K and same upper conductor cut.
        high_outer=cc((t-k1)*E)
        v=k1*S;six=7+g*(v+ln2)
        tail=(-D(5)/9*ln2).exp()*(1+g*ln2/(six-g*ln2))**D('3.5')
        q2=coeff2*high_outer
        q4=coeff4*high_outer*six**D('3.5')*(-5*v/9).exp()/(1-tail)
        x=k0*S;y=x-8*ln2
        compact=c((t-k0)*E+8*ln2)*(1+x+x*x/8)+c(t*E)*(1+y+y*y/8)/256
        q5=up*S**2*compact*((k0-D('.25'))*S).exp()*D('.09')*inner/(a*S)
        vectors=list(middle_vectors(S,E,t,k0,k1,delta,b,a,c,True,True))
        if split_middle:
            vectors+=list(middle_vectors_split(S,E,t,k0,k1,delta,b,a,c,excluded_outer=excluded_outer,primes=split_primes))
        if grouped_middle:
            vectors+=list(middle_vectors_grouped(S,E,t,k0,k1,delta,b,a,c,excluded_outer=excluded_outer,groups=group_pairs))
        lowcoeff=None
        if dynamic_fifth:
            from r06_low_character_bound import fifth_constants
            lowcoeff=fifth_constants(S,k0,delta,a,b,E=E)
        candidates.append((k0,k1,q2,q4,q5,vectors,lowcoeff))
    result=D(0);used={}
    assert not layer_lee or dynamic_fifth
    assert not weighted_lee or layer_lee
    for weight,W0,Wm,Wp,W5,W5raw,early,left,right,x,pcap in layers:
        G0,Gm,Gp=geom_norm*W0,geom_norm*Wm,geom_norm*Wp*(-S/2).exp()
        def price(row):
            k0,k1,q2,q4,q5,vectors,lowcoeff=row
            mid=medium_scale*min(A*G0+B*Gm+C*Gp for A,B,C in vectors)
            lowprice=q5*W5
            if lowcoeff is not None:
                lc=lowcoeff[0 if early else 1]
                if layer_lee:
                    from r06_low_character_bound import fifth_constants
                    actual=fifth_constants(S,k0,delta,a,b,w_left=left,w_right=right,p1_min=x,E=E)
                    lc=min(lc,actual[0 if early else 1])
                    if weighted_lee:
                        averaged=fifth_constants(S,k0,delta,a,b,w_left=left,w_right=right,p1_min=x,p1_cap_floor=pcap,E=E)
                        lc=min(lc,averaged[0 if early else 1])
                lowprice=min(lowprice,q5*W5raw*lc/D('.09'))
            return mid+q2*Wm+q4*W0+lowprice
        chosen=min((price(row),index,row) for index,row in enumerate(candidates))
        cost,_,row=chosen
        result+=weight*cost
        used[row[:2]]=used.get(row[:2],0)+1
    return result+fixed+D('1e-13'),result,fixed,used

if __name__=='__main__':
    from sys import argv
    print(total(*argv[1:]))
