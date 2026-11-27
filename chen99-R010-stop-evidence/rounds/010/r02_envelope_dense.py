"""Denser common trapezoid envelope, same rigorous recursive sieve as r02_envelope_verify."""
from pathlib import Path
from functools import cache
import sys,time
HERE=Path(__file__).resolve().parent
sys.path[:0]=[str(HERE.parent/'006'),str(HERE.parent/'009')]
from r05_envelopes import envelope
from r05_refine import parameters
from r02_envelopes import items
from fractions import Fraction as F

def verify(T=80,z=5000):
    B=4010000000000000000;p=parameters(32,z,38);span=p['span']
    # Retain every old profile. Add legal T and Y on a denser mesh, never interpolate bounds.
    menu=set(items)
    for t in (*range(6,25),*range(25,151,2),*range(156,251,6)):
        for y in (max(7,t-5),max(7,t),t+3,t+7,t+11,t+17,t+25):menu.add((t,y))
    for t in (T-4,T-3,T-2,T-1,T,T+1,T+2,T+3,T+4):
        for y in range(max(7,t-4),t+26,2):menu.add((t,y))
    profiles={t:[(int(n),c,s) for u,y in sorted(menu,key=lambda a:(float(a[0]),a[1])) for n,c,s in (envelope(T,u,y,t),)] for t in (0,1)}
    old={t:[(int(n),c,s) for u,y in items for n,c,s in (envelope(T,u,y,t),)] for t in (0,1)}
    print('reference T, profile count',T,len(menu),flush=True)
    # Adaptive finite shortlist via numerical candidate choice, then exact bound per actual node.
    # Include old profiles in the shortlist, guaranteeing every old bound remains available.
    # Box sampling merely selects admissible bounds, no claim that omitted ones are dominated.
    @cache
    def shortlist(fpow,dc,lower):
        fs=1<<fpow;ds=dc*1024
        lines=profiles[lower];scores=set(old[lower]);sgn=1 if lower else -1
        for f in (fs,3*fs//2,2*fs-1):
            for disc in (ds,ds+512,ds+1023):
                # maximize sign-specific affine expression with float only to select actual envelope.
                def score(row):
                    n,c,s=row;return sgn*n/f-c-s*disc
                for q in sorted(lines,key=score,reverse=True)[:3]:scores.add(q)
        return tuple(scores)
    def raw(f,d,lo):
        cand=shortlist(f.bit_length()-1,d//1024,lo)
        if lo:return max(n//f-c-s*d for n,c,s in cand)
        return min((n+f-1)//f+c+s*d for n,c,s in cand)
    rows=[r for r in p['primes'] if r[0]!=3];counter=0
    def visit(d,f,lx,dy,k,stop,lo):
        nonlocal counter
        counter+=1
        v=raw(f,dy,lo)
        if not lo:
            v=min(v,B//d+1)
            if lx<span:v=min(v,2000*B//(f*(span-lx))+1+2000000+2**k*(2003000000//d+1))
        for j in range(stop):
            if lo and v<=0:return 0
            q,lg,ds=rows[j];nf=f*(q-1);nd=dy+ds
            if not lo and raw(nf,nd,True)<=0:break
            v-=visit(d*q,nf,lx+lg,nd,k+1,j,not lo)
        return max(0,v)
    _,lg,dc=next(r for r in p['primes'] if r[0]==3)
    lower=visit(3,2,lg,dc,1,len(rows),True)-z-2005000000
    print('lower',lower,'gain vs old',lower-4755384658808120,'nodes',counter,'boxes',shortlist.cache_info(),flush=True)
    return lower
if __name__=='__main__':verify(int(sys.argv[1]) if len(sys.argv)>1 else 80)
