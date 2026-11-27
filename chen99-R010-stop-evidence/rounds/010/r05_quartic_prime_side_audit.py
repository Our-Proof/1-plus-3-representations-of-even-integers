"""Directed audit of the single 3-power prime summand availability lemma."""
from fractions import Fraction as F
from math import factorial,ceil
from r05_dyadic import log
H=4*10**18
assert 44000**4<H
Llo,Lhi=log(H);assert Llo>42 and Lhi<F('42.84')
assert log(4)[1]<F('1.4')
assert log(3*(1+F(1,44000)))[1]<F('1.1')
# Minimal 3-power F with (F-1)^4>N obeys F/3-1<=N^(1/4), so
# phi(F)=2F/3 <=2(N^(1/4)+1)<2.01 N^(1/4).
assert 2+F(2,44000)<F('2.01')
assert F('1.21')-F(1,2)>0 and (F('1.21')-F(1,2))**2>F(1,2)
# GM 1.2, cyclotomic absolute disc per degree <=log F <=L/4+1.1.
# Both endpoints x in [N/4,N/2], L>=42; all normalized factors below decrease in L.
pilo=F('3.14159');l=F(42);d=l-F('1.4')
C=F('1.21')*((1/(2*pilo)+3/d)*(F(1,4)+F('1.1')/l)+1/(8*pilo)+1/(4*pilo*l)+6/(d*l))
assert C<F('.15')
assert Lhi**2/44000<F('.043')
slack=1/F('8.04')-F('.15')*F('.043')-F(1,9)
assert slack>0 and slack*F(44000**3)/Lhi>1
print('GM normalized two-end error cap',float(C),'extra margin over N^.75/(9L)',float(slack))
# Fixed F=59049 branch. BMOR Thm 1.9: 1e4<q<=1e5 and q!=2 mod4; x<=1e11.
f=3**10;x=10**11;assert 10000<f<=100000 and f%4!=2
assert (f-1)**4<2**64 and x<H//2
loghi=F('25.33');assert log(x)[1]<loghi and 316228**2>x
raw=(F(x,2*f//3)-F('2.072')*316228)/loghi
assert raw>74419 and ceil(raw)==74420
print('BMOR integer prime count lower',ceil(raw),'after removing <=63 distinct prime divisors',ceil(raw)-63,'upper target',(f-1)**4)
# Chosen sigma makes every target residue N-sigma a reduced residue modulo 3^k.
for n in (0,1,2):
    sig=-1 if n==1 else 1
    assert (n-sig)%3
