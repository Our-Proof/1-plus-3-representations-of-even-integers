"""Exact-integer comparison of the common kernel envelopes, with rigorous dominance pruning."""
from pathlib import Path
from functools import cache
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'006'))
from r05_envelopes import envelope
from r05_refine import parameters
from r02_envelopes import items
def verify(T=80,z=5000):
    B=4010000000000000000
    p=parameters(32,z,38);span=p['span']
    profiles={t:[(int(n),c,s) for u,y in items for n,c,s in (envelope(T,u,y,t),)] for t in (0,1)}
    @cache
    def shortlist(fpow,dc,lower):
        fs=1<<fpow;ds=dc*1024
        lines=profiles[lower];kept=[]
        for n,c,s in lines:
            for nn,cc,ss in lines:
                gain=(nn-n)*(1 if lower else -1)
                f=(2*fs-1) if gain>=0 else fs
                d=ds+1023 if ss>=s else ds
                if gain>=f*(cc-c+(ss-s)*d+2):break
            else:kept.append((n,c,s))
        assert kept
        return kept
    def raw(f,d,lo):
        cand=shortlist(f.bit_length()-1,d//1024,lo)
        if lo:return max(n//f-c-s*d for n,c,s in cand)
        return min((n+f-1)//f+c+s*d for n,c,s in cand)
    rows=[r for r in p['primes'] if r[0]!=3]
    def visit(d,f,lx,dy,k,stop,lo):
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
    return visit(3,2,lg,dc,1,len(rows),True)-z-2005000000
if __name__=='__main__':print(verify(),flush=True)
