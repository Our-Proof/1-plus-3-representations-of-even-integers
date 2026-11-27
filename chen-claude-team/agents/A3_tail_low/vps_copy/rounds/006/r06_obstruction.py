"""Upper bound for every real (a,b) with b>=1/3 in the present Chen budget."""
from decimal import Decimal as D, getcontext

getcontext().prec=50
G=D('1.78107')
one=D(1)
third=one/3
slack=D('1e-35')


def cell_bound(a,A,b,B,t):
    # For b>=1/3 all the triple integrals end at 1-2b; enlarge the cell.
    x=max(A,min(b,t-2*G*a))
    I=(x/A).ln()+2*G*a/t*(b*(t-x)/(x*(t-b))).ln()
    k=1-2*B
    if k>A:
        # log(w)>=2(w-1)/(w+1), with an explicit primitive.
        C=2*k*(k*(1-A)/(A*(1-k))).ln()-4*B*(1/(1-k)-1/(1-A))
    else:
        C=D(0)
    return 1/a - I/(2*A)-G/t*C+slack


def certify(t,target):
    # The omitted a<=.04 portion has I>=log((1/3)/.04)>2.12.
    # b>=1/3, b<=t-a, a>.04 implies b<.43 and a<.14.
    queue=[(D('.04'),D('.14'),third-slack,D('.43'))]
    num=0
    worst=D('-100')
    while queue:
        a,A,b,B=queue.pop()
        if a+b>t+slack:
            continue
        upper=cell_bound(a,A,b,B,t)
        if upper<target:
            num+=1
            worst=max(worst,upper)
            continue
        assert max(A-a,B-b)>D('1e-6'), (a,A,b,B,upper)
        if A-a>=B-b:
            mid=(a+A)/2
            queue.extend(((a,mid,b,B),(mid,A,b,B)))
        else:
            mid=(b+B)/2
            queue.extend(((a,A,b,mid),(a,A,mid,B)))
    return num,worst


if __name__=='__main__':
    for L,t,threshold in [(2000,D('.466'),D('-.14')),(1000,D('.432'),D('-1.5'))]:
        print(L,*certify(t,threshold))
