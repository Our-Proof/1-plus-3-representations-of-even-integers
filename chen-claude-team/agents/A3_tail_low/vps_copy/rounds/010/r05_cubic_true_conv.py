"""Exact finite-group convolution of three genuine prime lists on h*3 and h*3*r.
Uses GMP integer multiplication with no-carry digit packing, not triple enumeration.
"""
import ctypes as C
from itertools import product
from math import prod,isqrt,gcd
from array import array
from pathlib import Path
import sys
assert sys.byteorder=='little' and array('I').itemsize==4 and array('Q').itemsize==8

class MPZ(C.Structure):
    _fields_=[('alloc',C.c_int),('size',C.c_int),('limbs',C.c_void_p)]
g=C.CDLL('libgmp.so.10')
init=g.__gmpz_init;init.argtypes=[C.POINTER(MPZ)];init.restype=None
clear=g.__gmpz_clear;clear.argtypes=[C.POINTER(MPZ)];clear.restype=None
imp=g.__gmpz_import;imp.argtypes=[C.POINTER(MPZ),C.c_size_t,C.c_int,C.c_size_t,C.c_int,C.c_size_t,C.c_void_p];imp.restype=None
exp=g.__gmpz_export;exp.argtypes=[C.c_void_p,C.POINTER(C.c_size_t),C.c_int,C.c_size_t,C.c_int,C.c_size_t,C.POINTER(MPZ)];exp.restype=C.c_void_p
mul=g.__gmpz_mul;mul.argtypes=[C.POINTER(MPZ),C.POINTER(MPZ),C.POINTER(MPZ)];mul.restype=None
sizeinbase=g.__gmpz_sizeinbase;sizeinbase.argtypes=[C.POINTER(MPZ),C.c_int];sizeinbase.restype=C.c_size_t

def multiply(a,b,out_len):
    # All operands are unsigned byte arrays in little-endian order.
    x,y,z=MPZ(),MPZ(),MPZ()
    for v in (x,y,z):init(C.byref(v))
    try:
        ab=(C.c_ubyte*len(a)).from_buffer(a);bb=(C.c_ubyte*len(b)).from_buffer(b)
        imp(C.byref(x),len(a),-1,1,0,0,ab);imp(C.byref(y),len(b),-1,1,0,0,bb)
        mul(C.byref(z),C.byref(x),C.byref(y))
        # Size in limbs is an upper bound on exported bytes (GMP limb=unsigned long).
        assert (sizeinbase(C.byref(z),2)+7)//8<=out_len
        result=bytearray(out_len);rb=(C.c_ubyte*len(result)).from_buffer(result);count=C.c_size_t()
        exp(rb,C.byref(count),-1,1,0,0,C.byref(z));assert count.value<=out_len
        return result
    finally:
        for v in (x,y,z):clear(C.byref(v))

def primitive(p):
    assert p>=3 and all(p%d for d in range(2,isqrt(p)+1))
    for w in range(2,p):
        seq=[pow(w,i,p) for i in range(p-1)]
        if len(set(seq))==p-1:
            out=[-1]*p
            for i,v in enumerate(seq):out[v]=i
            return out
    raise RuntimeError('primitive root')

class Shape:
    def __init__(self,ps):
        self.ps=ps;self.rs=[p-1 for p in ps];self.logs=[primitive(p) for p in ps]
        self.strides=[prod(self.rs[:i]) for i in range(len(ps))]
        self.n=prod(self.rs)
        self.rad=[2*r-1 for r in self.rs];self.pad=[prod(self.rad[:i]) for i in range(len(ps))]
        self.nn=prod(self.rad)
        # Precomputed index maps, constructed in least-significant-axis-first order.
        ix=array('I',[0]);fold=array('I',[0]);
        for r,s,t in zip(self.rs,self.strides,self.pad):
            ix=array('I',(v+t*i for i in range(r) for v in ix))
            fold=array('I',(v+s*(i%r) for i in range(2*r-1) for v in fold))
        assert len(ix)==self.n and len(fold)==self.nn
        assert ix[-1]*2==self.nn-1
        self.ix,self.fold=ix,fold
    def hist(self,ps):
        hist=[0]*self.n;axes=list(zip(self.ps,self.logs,self.strides))
        for p in ps:
            i=0
            for q,lg,s in axes:
                a=lg[p%q];assert a>=0;i+=a*s
            hist[i]+=1
        assert sum(hist)==len(ps)
        return hist
    def convolution(self,a,b):
        assert len(a)==len(b)==self.n
        mass=sum(a)*sum(b);digit=4 if mass<2**32 else 8
        assert mass<256**digit
        ln=(self.ix[-1]+1)*digit
        za=bytearray(ln);zb=bytearray(ln);fmt='I' if digit==4 else 'Q'
        av=memoryview(za).cast(fmt);bv=memoryview(zb).cast(fmt)
        for i,x,y in zip(self.ix,a,b):av[i]=x;bv[i]=y
        del av,bv
        z=multiply(za,zb,self.nn*digit);del za,zb
        out=[0]*self.n
        for k,v in zip(self.fold,memoryview(z).cast(fmt)):
            if v:out[k]+=v
        assert sum(out)==mass
        return out
    def triple(self,lists):
        a,b,c=map(self.hist,lists)
        return self.convolution(self.convolution(a,b),c)

def prime_slab():
    al,ah,bl,bh,cl,ch=5000,499992,904041,991470,996350,8019686
    assert ah<bl and bh<cl and ah*bh*ch<=4*10**18-5001
    flags=bytearray(b'\1')*(ch+1);flags[:2]=b'\0\0'
    for p in range(2,isqrt(ch)+1):
        if flags[p]:flags[p*p::p]=b'\0'*((ch-p*p)//p+1)
    A=[p for p in range(al+1,ah+1) if flags[p]]
    B=[p for p in range(bl+1,bh+1) if flags[p]]
    C=[p for p in range(cl+1,ch+1) if flags[p]]
    assert tuple(map(len,(A,B,C)))==(40869,6326,462770)
    return A,B,C

def verify_toy():
    s=Shape([3,5,7]);lists=([11,13,17],[19,23,29],[31,37,41]);true=[0]*s.n
    # Exact direct toy check of group packing and folding.
    true_idx=0
    for a,b,c in product(*lists):
        for p,lg,st in zip(s.ps,s.logs,s.strides):true_idx+=lg[a*b*c%p]*st
        true[true_idx]+=1;true_idx=0
    assert s.triple(lists)==true

if __name__=='__main__':
    verify_toy();h=tuple(map(int,sys.argv[1:4])) if len(sys.argv)==4 else (17,19,23)
    assert 17<=h[0]<h[1]<h[2]<=149
    lists=prime_slab();mass=prod(map(len,lists));print('prime populations',tuple(map(len,lists)),'raw distinct products',mass,flush=True)
    base=Shape(h+(3,));A=base.triple(lists);loss=[0]*base.n
    print('base group units',base.n,'min/max',min(A),max(A),flush=True)
    for r in (5,7,11,13):
        more=Shape(h+(3,r));X=more.triple(lists);assert more.n==base.n*(r-1)
        largest=0
        for j in range(base.n):
            vs=[X[j+k*base.n] for k in range(r-1)]
            assert sum(vs)==A[j]
            largest=max(largest,max(vs));loss[j]+=max(vs)
        print('wheel exclusion',r,'max slice',largest,flush=True)
        del more,X
    low=max(0,min(x-y for x,y in zip(A,loss)))
    print('h',prod(h),'true simultaneous hit lower in slab',low,flush=True)
    assert low>0
