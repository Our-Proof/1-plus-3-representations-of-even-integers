"""Interval upper bound for the extra all-large-triples penalty at b<=1/3."""
from r06_obstruction import D,G,third,slack


def cell_bound(a,A,b,B,t):
    s=t/a
    f=min(D(1),2*D('1.781073')*(s-1).ln()/s) if s<=4 else D(1)
    x=max(A,min(b,t-2*G*a))
    I=(x/A).ln()+2*G*a/t*(b*(t-x)/(x*(t-b))).ln()
    k=1-2*B
    end=min(b,k)
    C=D(0)
    if end>A:
        C=2*k*(end*(1-A)/(A*(1-end))).ln()-4*B*(1/(1-end)-1/(1-A))
        width=(end-A)/8
        for j in range(1,9):
            u=A+j*width
            C+=2*width*(k-u)**3/(3*u*(1-u)**4)
    if B<third:
        C+=4*((1-B)/(2*B)).ln()-8*(D('1.5')-1/(1-B))
    return f/a-I/(2*A)-G/t*C+slack


def certify(t,target):
    # For a<.03, b>=.25, 1/a - log(b/a)/(2a)<-2.
    queue=[(D('.03'),D('.22'),D('.25'),third+slack)]
    num=0
    worst=D(-100)
    while queue:
        a,A,b,B=queue.pop()
        if a+b>t+slack or A+3*B<1-slack or 2*a>t+slack:
            continue
        upper=cell_bound(a,A,b,B,t)
        if upper<target:
            num+=1
            worst=max(worst,upper)
            continue
        assert max(A-a,B-b)>D('.0000005'),(a,A,b,B,upper)
        if A-a>=B-b:
            mid=(a+A)/2
            queue.extend(((a,mid,b,B),(mid,A,b,B)))
        else:
            mid=(b+B)/2
            queue.extend(((a,A,b,mid),(a,A,mid,B)))
    return num,worst

if __name__=='__main__':
    for L,t,threshold in [(2000,D('.466'),D('-.005')),(1000,D('.432'),D('-1.15'))]:
        print(L,*certify(t,threshold),flush=True)
