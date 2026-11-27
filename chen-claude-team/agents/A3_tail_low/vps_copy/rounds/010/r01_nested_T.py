"""Choose a complete finite-medium T locally at actual fixed-prime seams."""
from decimal import Decimal as D,ROUND_CEILING,getcontext
from pathlib import Path
import json,sys
from r01_qsum import price as abel
getcontext().prec=50
UNIT=1<<58;TINY=D('1e-30')
def up(x):return int(x.to_integral_value(rounding=ROUND_CEILING))

def advance(values,S,E,a,step,upper,v,Tlo,eps,Thi=None,exact=None):
    """Process actual primes Tlo<p<=Thi, or Tlo<p<N^a if Thi omitted."""
    z=a*S;top=len(values[0])-1
    floor=D(Tlo).ln()*S/E-TINY
    roof=D(Thi).ln()+TINY if Thi is not None else z
    roof=min(roof,z)
    assert 0<floor<roof and all(len(x)==top+1 for x in values)
    scale=(1+v)/(2*(2 if upper else 1)*a)
    for k in range(int(floor/step)+1,up(roof/step)+1):
        left,right=max(floor,(k-1)*step),min(roof,k*step)
        if right<=left:continue
        # Every actual prime of this layer in this tag lies in the expanded
        # interval. The same tag may occur in an adjacent physical layer,
        # but the ACTUAL subsets are disjoint and remain prime-ordered.
        local=eps
        for threshold,loc in ((5000000,'.000024261'),(3500000,'.000033310'),(2000000,'.000042861')):
            if left>D(threshold).ln()+TINY:
                local=min(local,D(loc));break
        mass=(right/left).ln()+(1+local).ln()
        if left>=22:
            r=lambda t:D('.12')*t*(-t/2).exp()
            mass=min(mass,((right/left).ln()+r(left)+r(right))/(1-(-left).exp()))
        im=up((mass+TINY)*UNIT)
        if exact is not None:im=min(im,exact.get(k,0))
        if im==0:continue
        fail=up((scale*(1+eps)*z/left+TINY)*UNIT)
        out=[row[:] for row in values]
        for initial in (0,1):
            for B in range(top+1):
                nmax=(top-B)//k+1;more=0
                for n in range(nmax,0,-1):
                    end=B+n*k;e=initial^(n%2);tested=(e==int(upper))
                    if end>top:
                        more=fail if tested else 0
                        continue
                    d=UNIT*(n+1);proceed=values[e][end]+(im*more+d-1)//d
                    if tested:more=fail if end+k>top else min(fail,proceed)
                    else:more=proceed
                out[initial][B]+=(im*more+UNIT-1)//UNIT
        values=out
    return values

def run(paths,output=None,mass_file=None):
    rows=sorted((json.loads(Path(p).read_text()) for p in paths),key=lambda x:x['T'])
    first=rows[0];S,E,a,step=map(D,(first['S'],first['E'],first['a'],first['step']));top=first['top']
    # All seam arrays use the same guard formula and full normalisation.
    v=max(D(row['guard']) for row in rows)
    assert all((D(r['S']),D(r['E']),D(r['a']),D(r['step']),r['unit'],r['top'])==(S,E,a,step,UNIT,top) for r in rows)
    assert all(D(r['guard'])==v for r in rows)
    assert all(rows[i]['T']<rows[i+1]['T'] for i in range(len(rows)-1))
    assert up(D('.21')*S/step)+2*up(a*S/step)<top
    exact={}
    if mass_file:
        m=json.loads(Path(mass_file).read_text());assert (D(m['S']),D(m['E']),D(m['step']),m['unit'])==(S,E,step,UNIT)
        exact={key:{int(k):v for k,v in vals.items()} for key,vals in m['layers'].items()}
    outs={};seamstats={}
    for upper,field in ((False,'lower_values'),(True,'upper_values')):
        values=[r[:] for r in first[field]]
        stats=[]
        for current,nxt in zip(rows,rows[1:]):
            values=advance(values,S,E,a,step,upper,v,current['T'],D(current['eps']),nxt['T'],exact.get(f"{current['T']}_{nxt['T']}"))
            chosen=sum(a>b for xs,ys in zip(values,nxt[field]) for a,b in zip(xs,ys))
            stats.append((nxt['T'],chosen))
            # Select only one COMPLETE continuation per real prefix+sign.
            values=[[min(x,y) for x,y in zip(xs,ys)] for xs,ys in zip(values,nxt[field])]
        last=rows[-1]
        values=advance(values,S,E,a,step,upper,v,last['T'],D(last['eps']))
        outs[field]=values[0];seamstats[field]=stats
    lower=(1-2*(-S).exp())*(1-v)/(2*a)-D(outs['lower_values'][0])/UNIT-TINY
    state=outs['upper_values'];p=[(1+v)/(4*a)+D(w)/UNIT for w in state]
    small=abel(p,a,D('.21'),S,step)
    print('nested T', [x['T'] for x in rows], 'lower>',lower,'small q<',small,'net>',lower-small,'seams',seamstats,flush=True)
    if output:
        info={'T':rows[0]['T'],'nested-T':[r['T'] for r in rows],'S':str(S),'E':str(E),'a':str(a),'b':'.326','step':str(step),
              'unit':UNIT,'guard':str(v),'lower':str(lower),'state':state,'seamstats':seamstats,
              'terminal_sources':[str(x) for x in paths]}
        if mass_file:info['finite_mass_source']=str(mass_file)
        target=Path(output);tmp=target.with_suffix(target.suffix+'.tmp');tmp.write_text(json.dumps(info,separators=(',',':'))+'\n');tmp.replace(target)

if __name__=='__main__':
    from argparse import ArgumentParser
    p=ArgumentParser();p.add_argument('terminals',nargs='+');p.add_argument('--output');p.add_argument('--mass-file');a=p.parse_args()
    run(a.terminals,a.output,a.mass_file)
