"""Classify an entire translated 210-window; replay only near-capacity geometries."""
from itertools import combinations
from math import prod
from r07_margin import Q,PAIRS,BASE,LOW,OTHERS,GROW,ROOT,O,MARGIN,EXTRAS,bounds,common,costs
import sys

FOUR=22479422533
SENTINEL=10**12
def geometry(indices):
    mask=sum(1<<i for i in indices)
    top=BASE+sum(GROW[i] for i in indices)+sum(PAIRS[j][i] for i,j in combinations(indices,2))
    bottom=max([ROOT]+[LOW[i] for i in indices]+[v for m,v in OTHERS if m&mask==m])
    return bottom-(top+999999)//10**6-FOUR

def run(d,extra=3,outer=0):
    d=d//210*210
    end=O+d
    # At every delta <= d, dropping all residue prohibitions gives a valid bill.
    w,_,liy,_=common(d)
    plain=max(bounds((w,liy))[0][1],bounds((w,liy))[1][1])
    record=[];near=[];fixes=[];weak=0;count=0;plains=0
    def visit(j,indices,mask,divisor,top,low):
        nonlocal weak,count,plains
        first=(O//divisor+1)*divisor
        if first>end:return
        count+=1
        charge=low-(top+999999)//10**6-FOUR
        if charge<=plain+SENTINEL:
            charge=max([low]+[v for m,v in OTHERS if mask&m==m])-(top+999999)//10**6-FOUR
        if charge<=plain+SENTINEL:
            # The generic old mask does not restrict any of the proposed new primes.
            good=tuple(p for i,p in enumerate(Q) if i not in indices)
            bills=bounds(costs(d,good))
            margin=charge-max(z[1] for z in bills)
            near.append((margin,tuple(Q[i] for i in indices),first,divisor,charge,bills))
            if margin<=0 and not indices and outer:
                # Handle the most populated class with <=5 actual outer nondivisors.
                from r07_outer import certify
                outer_record=certify(d)
                record.append((outer_record[0],(),outer_record[1]))
            elif margin<=0:
                weak+=1
                assert (end-first)//divisor<100
                hits=0
                for n in range(first,end+1,divisor):
                    actual=tuple(k for k,p in enumerate(Q) if n%p==0)
                    if actual!=indices:continue
                    hits+=1
                    # For a genuine scarce target, evaluate at its own delta and use
                    # exactly the external nondivisors, with the original star as fallback.
                    extended=good+tuple(p for p in EXTRAS[:extra] if n%p)
                    actual_d=max(n-O,8*10**9)
                    candidates=[(bounds(costs(actual_d,qs)),qs) for qs in (good,extended)]
                    chosen,qs=min(candidates,key=lambda row:max(v[1] for v in row[0]))
                    final=charge-max(v[1] for v in chosen)
                    assert final>0,(n,final)
                    record.append((final,tuple(Q[i] for i in indices),n))
                    fixes.append((n,charge,chosen,final,qs[len(good):]))
                if not hits:fixes.append((first,charge,'no exact masked target',0,()))
            else:record.append((margin,tuple(Q[i] for i in indices),first))
        else:plains+=1
        for i in range(j,len(Q)):
            nd=divisor*Q[i]
            if nd>end:break
            nt=top+GROW[i]+sum(PAIRS[i][k] for k in indices)
            visit(i+1,indices+(i,),mask|1<<i,nd,nt,max(low,LOW[i]))
    visit(0,(),0,210,BASE,ROOT)
    assert min(record)[0]<SENTINEL
    print('radius, end, target count',d,end,d//210)
    print('tested masks, plain-dismissed, near, weak',count,plains,len(near),weak)
    print('weak-mask resolution',fixes)
    print('thinnest',sorted(record)[:5])
    print('empty',geometry(()),bounds(costs(d,tuple(Q))))
if __name__=='__main__':run(*(int(x) for x in sys.argv[1:]))
