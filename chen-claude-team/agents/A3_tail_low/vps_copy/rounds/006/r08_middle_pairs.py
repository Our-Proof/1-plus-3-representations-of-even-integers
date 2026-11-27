"""For each bin of a, coalesce c-bin masses under the b-endpoint it allows."""
from bisect import bisect_right
from math import isqrt
import json,sys
from r08_23 import B,Z
from r08_p2_fine import prime_list,dusart_upper

def data(z=Z,astep=24,cstep=128,compact=False):
    bmax=isqrt((B-1)//(z+1))
    cexact=bmax+bmax//cstep+16
    ps=prime_list(cexact)
    def pi(t):
        if t<=cexact:return bisect_right(ps,t)
        return dusart_upper(t,ps)
    cmax=(B-1)//(z+1)**2
    cedges=[z]
    prefix=[pi(z)]
    while cedges[-1]<cmax:
        v=min(cmax,cedges[-1]+cedges[-1]//cstep)
        cedges.append(v)
        prefix.append(max(prefix[-1],pi(v)))
    lo=z
    groups=[]
    while (lo+1)**3<B:
        hi=lo+lo//astep
        az=pi(hi)-pi(lo)
        if compact:
            groups.append([lo,hi,az,pi(lo)])
            lo=hi
            continue
        table={}
        for i,(u,v) in enumerate(zip(cedges,cedges[1:])):
            if v<=lo: continue
            c0=max(lo,u)
            t=min(v,(B-1)//((lo+1)*(c0+1)),bmax)
            if t<=lo:break
            # Partial first c bin remains inside the exact prefix.
            mass=prefix[i+1]-(prefix[i] if u>=lo else pi(lo))
            table[t]=table.get(t,0)+az*mass
        groups.append([lo,[[t,str(w)] for t,w in sorted(table.items())],hi,az])
        lo=hi
    return [bmax,cedges,prefix,groups] if compact else groups
if __name__=='__main__':
    args=sys.argv[1:]
    compact='--compact' in args
    args=[x for x in args if x!='--compact']
    print(json.dumps(data(*(int(s) for s in args),compact=compact),separators=(',',':')))
