"""Independent integer replay of the refined tapered lower bound with an anchor."""
import argparse
from r05_refine import parameters
from r05_trapezoid import B

def lower_bound(profile, known, anchor, z):
    mass = int(profile["mass"])
    degree, basic, slope = map(profile.__getitem__, ("degree", "plain", "slope"))
    span = profile["span"]
    odd = {p: (u,v) for p,u,v in profile["primes"]}
    rows = [(p,u,v) for p,(u,v) in odd.items() if p not in known and p!=anchor]

    def lower(d,phi,u,v,k,end):
        value = (mass-degree)//phi - basic - slope*v
        for i in range(end):
            if value <= 0:
                return 0
            r,lu,dv = rows[i]
            value -= upper(d*r,phi*(r-1),u+lu,v+dv,k+1,i)
        return max(0,value)

    def upper(d,phi,u,v,k,end):
        assert d < 2**60
        value = min((mass+degree+phi-1)//phi + basic + slope*v, B//d+1)
        if u < span:
            powers = 2_000_000 + 2**k*(2_003_000_000//d+1)
            value = min(value, 2000*B//(phi*(span-u))+1+powers)
        for i in range(end):
            r,lu,dv = rows[i]
            den = phi*(r-1)
            if (mass-degree)//den <= basic+slope*(v+dv):
                break
            value -= lower(d*r,den,u+lu,v+dv,k+1,i)
        return max(0,value)

    phi, u, v, k = (1,0,0,0) if anchor==1 else (anchor-1,*odd[anchor],1)
    return max(0,lower(anchor,phi,u,v,k,len(rows))-2_005_000_000-z)


if __name__ == "__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("threshold",type=int)
    parser.add_argument("missing",type=int)
    parser.add_argument("extras",type=int,nargs="*")
    parser.add_argument("--T",type=int,default=32)
    parser.add_argument("--split",type=int,default=38)
    parser.add_argument("--also",type=int,action="append",default=[])
    args=parser.parse_args()
    threshold,missing,extras=args.threshold,args.missing,args.extras
    z=40000
    profile=parameters(args.T,z,args.split)
    base={p for p,_,_ in profile['primes'] if p <= threshold and p != missing}
    base.update(args.also)
    # Missing 3 uses its one allowed p class. Missing 5 sieves the forbidden
    # p class in the unanchored tree, using all three other unit classes.
    anchor=3 if missing==3 else 1
    for q in extras or [0]:
        print(threshold,missing,q,lower_bound(profile,base | {q},anchor,z),flush=True)
