"""Find actual divisor patterns still requiring an additional sieve lower or a point certificate."""
from pathlib import Path
from collections import Counter
from r08_layers_audit import A,B,D,FOUR,read
from r08_scale_masks import load
import json

def run(limit=0,first_n=None,output=None):
    Q,S,P,base=load(read('r08-layer402.json'))
    low={():int(read('r08-lower402.json')['0'])}
    low.update({(int(q),):int(v) for q,v in read('r08-lower402.json').items() if int(q)})
    for name in ['r08-pairs402.json','r08-multi402.json']:
        if (D/name).exists():
            items=list(read(name).items())
            if first_n is not None:items=items[:first_n]
            low.update({tuple(map(int,k.split(','))):int(v) for k,v in items})
    if first_n is None and (D/'r08-extra402.json').exists():
        low.update({tuple(map(int,k.split(','))):int(v) for k,v in read('r08-extra402.json').items()})
    extra=[(sum(1<<Q.index(p) for p in qs),v) for qs,v in low.items() if len(qs)>1]
    growth=[S[j]-sum(P[max(i,j)][min(i,j)] for i in range(len(Q)) if i!=j) for j in range(len(Q))]
    fail=Counter();overlap=0;small=0;total=0;top=[];possible=set();worst=None
    def visit(i,ind,mask,d,t,lo):
        nonlocal total,small,overlap,worst
        n=B//d-(A-1)//d
        if n<=0:return
        total+=1
        effective=max([lo]+[v for req,v in extra if req&mask==req])
        net=effective-(t+999999)//1000000-FOUR
        if worst is None or net<worst[0]:
            worst=(net,tuple(Q[k] for k in ind))
        if net<=0:
            f=tuple(Q[k] for k in ind)
            fail[len(f)]+=1;overlap+=n
            top.append((n,f,-net))
            if n<=limit:
                small+=1;possible.update(range(((A-1)//d+1)*d,B+1,d))
        for j in range(i,len(Q)):
            nd=d*Q[j]
            if nd>B:break
            increment=growth[j]+sum(P[j][k] for k in ind)
            visit(j+1,ind+(j,),mask|1<<j,nd,t+increment,max(lo,low[Q[j],]))
    visit(0,(),0,210,base,low[()])
    top.sort(reverse=True)
    print('all masks, failing by size, upper sum of multiples, tiny patterns',total,dict(fail),overlap,small,len(possible))
    print('smallest margin and mask',worst)
    print('largest open moduli classes by count, with deficit',top[:10])
    if output:
        assert small==len(top)
        Path(output).write_text(json.dumps(dict(A=A,B=B,pairs=[qs for qs in low if len(qs)>1],targets=sorted(possible)),separators=(',',':'))+'\n')
    return top
if __name__=='__main__':
    import sys
    if sys.argv[1:2]==['--domain']:
        A,B=map(int,sys.argv[2:4]);run(0)
    elif len(sys.argv)>1:run(20,int(sys.argv[1]),sys.argv[2])
    else:run(20)
