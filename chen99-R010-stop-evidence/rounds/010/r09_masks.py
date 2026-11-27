"""Check true support masks in a window using two subset-product tables."""
from pathlib import Path
from math import prod
import argparse,json,sys
HERE=Path(__file__).resolve().parent
OLD=HERE.parent/'009'
sys.path.insert(0,str(OLD))
from r09_move_check import I
from r09_402_check import half_data

def read(path):return json.loads(path.read_text())
def original_fee(d,n0):
    d=I(d);x=I(n0-2);a=I('1.1')
    l,y,v,h=d.log(),x.log(),(2*d).log(),I(2).log()
    weighted=(d*l/(l-a)-(d-10**6)/(l-1)-d*h/(l-1)+d.sqrt()+4*d*h/l+
              d*x/((x-d)*(y-a))+d*(((y-a)/(v-a)).log()+h/(v-a)))/I('42.84')
    unit=(d+1)/((d+1).log()-a)
    return weighted.ceil(),unit.ceil()

def run(p,A,B,base,forced,forbidden,lo,fee,four,rebate=None):
    q=p['qs'];s=list(map(int,p['single']))
    mat={(i,j):int(c) for i,row in enumerate(p['pair']) for j,c in enumerate(row) if c}
    assert all(i>j for i,j in mat)
    gross=int(p['gross']);assert gross-sum(s)+sum(mat.values())==int(p['empty'])
    cut=len(q)//2
    sets={i for i,v in enumerate(q) if v in forced}
    avoids={i for i,v in enumerate(q) if v in forbidden}
    local=[(t,v) for t,v in lo if t<=set(q[:cut]) or t<=set(q[cut:])]
    mixed=[(sum(1<<q.index(p) for p in t),v) for t,v in lo if not (t<=set(q[:cut]) or t<=set(q[cut:]))]
    empty=[(set(),0)]
    def halves(indices):
        return sorted(((d,ac,cap,v,sum(1<<i for i in gone)) for d,ac,cap,v,gone
                       in half_data(q,indices,s,mat,local+empty)
                       if not (ac&sets or gone&avoids)),key=lambda row:row[0])
    L,R=halves(range(cut)),halves(range(cut,len(q)))
    exact_hits={}
    if base==30:
        fixed=base*prod(forced)
        available=[i for i,p in enumerate(q) if p not in forced|forbidden]
        assert forbidden=={7}
        def lattice():
            size=1<<len(available)
            ds=[1]*size
            ns=[0]*size
            for mask in range(size):
                if mask:
                    bit=mask&-mask
                    ds[mask]=ds[mask-bit]*q[available[bit.bit_length()-1]]
                d=fixed*ds[mask]
                ns[mask]=B//d-(A-1)//d-B//(7*d)+(A-1)//(7*d)
            for j in range(len(available)):
                step=1<<j
                for group in range(0,size,step*2):
                    for m in range(group,group+step):
                        ns[m]-=ns[m+step]
            dense_to_full=[sum(1<<q.index(p) for p in forced)]*size
            for m in range(1,size):
                bit=m&-m
                dense_to_full[m]=dense_to_full[m-bit]+(1<<available[bit.bit_length()-1])
            assert min(ns)>=0 and sum(ns)==B//fixed-(A-1)//fixed-B//(7*fixed)+(A-1)//(7*fixed)
            return {m:n for m,n in zip(dense_to_full,ns) if n}
        exact_hits=lattice()
    good_total=0;hitweak=0;seen=0;by_first={}
    groups={};count=0;weakcount=0;weakpoints=set()
    worst=None
    for dl,al,ul,ll,fl in L:
        cross={i:sum(mat.get((i,j),0) for j in al) for i in range(cut,len(q))}
        for dr,ar,ur,lr,fr in R:
            m=base*dl*dr
            if m>B:break
            begin=((A-1)//m+1)*m
            if begin>B: continue
            count+=1
            mask=fl|fr
            low=max(ll,lr,*[v if t&mask==t else 0 for t,v in mixed],0)
            upper=(gross+ul+ur+sum(cross[i] for i in ar)+999999)//10**6+four
            actual_fee=rebate(al,ar,fl,fr) if rebate is not None else fee
            net=low-upper-actual_fee
            if worst is None or net<worst[0]:worst=(net,tuple(p for i,p in enumerate(q) if mask>>i&1),begin)
            if base==30:
                real=exact_hits.get(mask,0)
                seen+=real
                if net>0:good_total+=real
                else:hitweak+=real
                head=tuple(q[i] for i in range(len(q)) if mask>>i&1 and q[i]!=11)[:1]
                record=by_first.setdefault(head,[0,0])
                record[net>0]+=real
            if net<=0:
                num=(B-begin)//m+1
                weakcount+=num
                if weakcount<10000:weakpoints.update(range(begin,B+1,m))
            key=tuple(p for i,p in enumerate(q) if mask>>i&1) if base==30 else ()
            if len(key)<=2 or (base==30 and len(key)==3 and key[0]==11):
                groups[key]=net
    print('lower/upper, masks, minimum (net, mask, first multiple)',A,B,count,worst)
    print('total weak hits',weakcount,'all candidates if <10000',sorted(weakpoints) if weakcount<10000 else 'many')
    if base==30:
        assert seen==sum(exact_hits.values())
        print('real 330 multiples avoiding 7; closed/open',seen,good_total,hitweak,'real masks',len(exact_hits))
        print('least additional divisor: [open,closed]',sorted(by_first.items()))
        for key,v in sorted(groups.items()):
            if len(key)<=2:print('exact',key,v,exact_hits.get(sum(1<<q.index(p) for p in key),0))
    return groups

def new406(radius,refined=False):
    n0=406*10**16//210*210
    d=radius//210*210
    fee=original_fee(d,n0)
    print('K top 42.85, fee weighted/unit',fee,'additional',d//210)
    lo={}
    def add(path,a,b):
        for k,v in read(path).items():
            t=tuple(sorted(int(p) for p in k.split(',') if p!='0'))
            lo[t]=max(lo.get(t,0),int(v)*a//b)
    for file in ('r08-lower402.json','r08-pairs402.json','r08-extra402.json'):
        add(OLD/file,4284,4285)
    add(OLD/'r08-lower406.json',1,1)
    add(HERE/'r08-full406.json',1,1)
    layer=read(OLD/'r08-layer406.json')
    callback=None
    if refined:
        assert I(d).log().a>32 and I(d+1).log().b<36 and d>=8*10**9
        qs=layer['qs']
        assert max(qs)**2<10000 and d>0
        scale=10**12
        parts={}
        def terms(active,mask,side):
            key=(mask,side)
            if key not in parts:
                aa=[scale//(qs[i]-1) for i in active]
                bb=[(scale+qs[i]-2)//(qs[i]-1) for i in active]
                parts[key]=len(aa),sum(aa),sum(bb),sum(a*a for a in aa)
            return parts[key]
        def callback(al,ar,fl,fr):
            kl,sa,sb,sc=terms(al,fl,0)
            kr,ta,tb,tc=terms(ar,fr,1)
            k=kl+kr
            # First two Bonferroni terms on theta(D); all product moduli < 10000.
            pairs=((sb+tb)**2-(sc+tc)+2*scale-1)//(2*scale)
            errors=(k*(k+1)*scale+2*840*32-1)//(2*840*32)
            prop=max(0,sa+ta-pairs-errors)
            theta=d*prop//scale
            return max(fee[0]-theta*100//4285,fee[1]-theta//36)
    return run(layer,n0+210,n0+d,210,set(),set(),
               [(set(t),v) for t,v in lo.items()],max(fee),23895855160,callback)
def new330(latest=False,force17=False,pair_snapshot=False,force13=False,force19=False):
    lo={}
    for path in [HERE/'r08-lower30.json',HERE/'r08-lower30-add.json',HERE/'r09-lower30-pairs.json',HERE/'r08-lower30-17.json',HERE/'r08-lower30-complement.json',HERE/'r08-lower30-last.json']:
        if path.exists():lo.update(read(path))
    frozen=('11','13','11,17','11,13','11,19','11,23','11,29','13,17','13,19',
            '11,17,19','11,17,23','11,19,23')
    if pair_snapshot:
        frozen+=('11,13,17','11,13,19','11,17,29','11,23,29','13,17,19',
                 '11,17,31','11,17,37','11,13,17,19','11,13,23','11,31','11,37')
    if pair_snapshot or not latest:
        lo={k:lo[k] for k in frozen}
    forced={11}|({17} if force17 else set())|({13} if force13 else set())|({19} if force19 else set())
    return run(read(HERE/'r08-layer30.json'),401*10**16,402*10**16,30,forced,{7},
               [(set(map(int,k.split(','))),int(v)) for k,v in lo.items()],0,21416854202)
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--radius',type=int,default=300000000000000)
    parser.add_argument('--330',action='store_true',dest='family')
    parser.add_argument('--bmr',action='store_true')
    parser.add_argument('--latest',action='store_true')
    parser.add_argument('--force17',action='store_true')
    parser.add_argument('--pair-snapshot',action='store_true')
    parser.add_argument('--force13',action='store_true')
    parser.add_argument('--force19',action='store_true')
    args=parser.parse_args()
    if args.family:new330(args.latest,args.force17,args.pair_snapshot,args.force13,args.force19)
    else:new406(args.radius,args.bmr)
