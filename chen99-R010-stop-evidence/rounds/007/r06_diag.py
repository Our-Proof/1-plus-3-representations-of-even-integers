"""Upper bound on the obtainable lower-bound certificate at L=1000."""
from decimal import Decimal as D, getcontext

getcontext().prec=46
L=D(1000);a=D('.093');b=D('.314');third=1/D(3);G=D('1.78107')


grid=2048
partial=[D(0)]
for i in range(2*grid):
    v=D(3)+D(i)/grid
    partial.append(partial[-1]+(v-2).ln()/((v-1)*grid))


def budget(t2,ts,t3,n=2048):
    t2,ts,t3=map(D,(t2,ts,t3))
    integral=D(0); hist=[0,0]
    for j in range(n):
        l=a+(b-a)*j/n; r=a+(b-a)*(j+1)/n
        sieves=(t2-l)/a
        k=max(0,int((sieves-3)*grid))
        assert k<=2*grid
        ros=max(1/a,2*G*(1+partial[k])/(t2-l))
        w=(ts-l)/2
        # Largest possible denominator in the available truncated Selberg cap.
        upper=w+D('1.28')/L
        if w>a: upper-=w*(w/a).ln()-(w-a)
        sel=G/upper
        hist[int(ros>sel)]+=1
        integral+=min(ros,sel)*(r/l).ln()/2
    triples=D(0)
    for left,right,weight in [(a,b,D('.5')),(b,third,D(1))]:
        h=(right-left)/n
        for j in range(1,n+1):
            u=left+h*j; b0=max(b,u)
            triples+=weight*h*((1-u-b0)/b0).ln()/(u*(1-u))
    switch=2*G*triples/(t3+D('2.56')/L)
    value=max(D(0),1/a-integral)*(1+1/L+4/L**2)-switch+D('1e-32')
    print(t2,ts,t3, 'ordinary upper-sieve charge at least',integral,'switch charge at least',switch,'certificate at most',value,'boxes',hist)
    return value

if __name__=='__main__':
    assert budget('.440','.486','.445')<D('-.10')
    budget('.474','.486','.445')
    budget('.474','.486','.460')
