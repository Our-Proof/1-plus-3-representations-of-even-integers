"""Resolve a particular low-end dyadic query by independently trial-dividing its 260 input rows."""
from r05_rescue import W,Q,BOUND,assign,group_rows,solve,small_primes
from r05_point import local_rows,crt
from r05_dyadic_split import primes,levels
from math import gcd,isqrt
import sys

def row_options(rows,K,c):
    ps=small_primes(isqrt(BOUND));masks={};initial={}
    for _,_,a in rows:
        if a in masks:continue
        ds=[]
        for d in range(a,BOUND+1,Q):
            if d<3 or d%2==0:continue
            for b in ps:
                if b*b>d:ds.append(d);break
                if d%b==0:break
            else:ds.append(d)
        d1=ds[0]; mask=0
        for e in ds[1:]:
            k=(e-d1)//(2*Q)
            if k<=K:mask|=1<<(k-1)
        masks[a]=mask;initial[a]=d1
    ks=solve(rows,masks,c,K);assert ks is not None
    return [(s,r,initial[a],None if k is None else initial[a]+2*Q*k,k) for (s,r,a),k in zip(rows,ks)]

def main():
    own=assign(); groups=group_rows(own)
    if len(sys.argv)>1:
        n=int(sys.argv[1]);assert n%2==0
        s=n%W;r=n%101
        if not r:
            from r05_ap_rows import ap_rows
            from r05_scaled import representative
            owners=ap_rows()
            if s not in owners: print('unused 101-divisible row');return
            d=representative(s,owners[s],100)
            print(n,'=',d,'+',n-d,'if the latter is prime');return
        if (r-1)%5>=len(own[s]):print('unused primary row');return
        t=own[s][(r-1)%5]
        row=next(v for v in local_rows(groups[t]) if v[:2]==(s,r));d=row[3]
        p1=(n-d)//101
        q=next((q for q in primes if p1%q==0),None)
        if q is None: print(n,'=',d,'+ 101 *',p1,'if the quotient is prime');return
        if q==17:e=row[4]
        else:
            K,c=levels.get(q,(31,6))
            match=row_options(groups[t],K,c)
            e=next(x[3] for x in match if x[:2]==(s,r))
        if e is None: print('unassigned fallback',q);return
        print('dividing branch',q,':',n,'=',e,'+ 101 *',(n-e)//101,'if the quotient is prime')
    else:
        t=1;q=43;K,c=levels.get(q,(31,6)); match=row_options(groups[t],K,c)
        s,r,d,e,k=next(v for v in match if v[3] and gcd(v[0],W)==1)
        a,m=crt([(1,2),(pow(101,-1,W),W),(-2*W*k,q)])
        p=a+((4005000000000000000//101-a+m-1)//m)*m
        while any((p+2*W*k)%ell==0 for ell in primes if ell<q) or pow(2,p-1,p)!=1:p+=m
        n=101*p+e
        from r05_point import A,B
        assert A<n<B and n%W==s and n%101==r and gcd(n,W)==1
        print('sample s,r,t,k,d1,dq,p,N',s,r,t,k,d,e,p,n,flush=True)
        sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parents[1]/'008'))
        from r09_pgs_edges import certify
        print('Lucas generators for d1,dq,p',certify(d),certify(e),certify(p))
if __name__=='__main__':main()
