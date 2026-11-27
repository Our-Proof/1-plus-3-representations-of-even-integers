"""Certify an upper bound on the lower-cutoff model when a+3b>=1, b<=1/3."""
from decimal import Decimal as D, getcontext
getcontext().prec=45
one=D(1)
third=one/3
g=D('1.78107')
slack=D('1e-34')


def primitive(v,k,m):
    # Integral of 2(k-mv)/(v(1-v)^2).
    return 2*k*(v/(1-v)).ln()+2*(k-m)/(1-v)


def cell(a,A,b,B,t):
    x=max(A,min(b,t-2*g*a))
    I=(x/A).ln()+2*g*a/t*(b*(t-x)/(x*(t-b))).ln()
    k=1-2*B
    first=max(D(0),primitive(b,k,1)-primitive(A,k,1)) if A<b else D(0)
    second=max(D(0),primitive(third,one,3)-primitive(B,one,3))
    if A<b:
        width=(b-A)/8
        for i in range(1,9):
            v=A+i*width
            # Next positive term of log((1-v-B)/B) = 2 atanh((k-v)/(1-v)).
            first+=2*width/(3*v*(1-v))*max(D(0),(k-v)/(1-v))**3
    M0=1/a
    if t/a<=4:
        M0=min(M0,2*D('1.78108')/t*(t/a-1).ln())
    return M0-I/(2*A)-g/t*(first+2*second)+slack


def certify(t,target):
    cells=[(D('.04'),D('.21'),D('.25'),third+slack)]
    num=0
    worst=D('-99')
    while cells:
        a,A,b,B=cells.pop()
        if a+b>t+slack or A+3*B<1-slack:
            continue
        upper=cell(a,A,b,B,t)
        if upper<target:
            num+=1
            worst=max(worst,upper)
        else:
            assert max(A-a,B-b)>D('1e-7'), (a,A,b,B,upper)
            if A-a>B-b:
                mid=(a+A)/2
                cells.extend(((a,mid,b,B),(mid,A,b,B)))
            else:
                mid=(b+B)/2
                cells.extend(((a,A,b,mid),(a,A,mid,B)))
    return num,worst


if __name__=='__main__':
    for L,t,threshold in [(2000,D('.466'),D('-.015')),(1000,D('.432'),D('-.9'))]:
        print(L,*certify(t,threshold),flush=True)
