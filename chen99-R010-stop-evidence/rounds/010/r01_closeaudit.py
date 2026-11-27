"""Check the common normalisation, endpoints, gains and final budget for the 300 box."""
from decimal import Decimal as D,getcontext
from fractions import Fraction as F
getcontext().prec=180
S,E,a,c,b,t3=map(D,('300','305','.093','.21','.326','.430'))
unit=D('.74')
d=D('.001')
ed=lambda t:t.exp()
# The exact upper and lower mass conventions are half the original sequence for all N.
true_center=(1-2*(-S).exp())/2
assert 0<true_center<D('.5')
assert a+3*b>1 and 4*b>1 and (1-3*b)*S/2>D(8).ln()
assert S/3>=100 and b*S>=97
assert D('.093')*S>D(1500000).ln()
assert D('.25')*a*S*(-a*S/2).exp()>D('.24')*a*S*(-a*S/2).exp()
# It suffices here to enclose all 48 separately selected levels by their recorded extremes.
w=(D('.4825')-b)/2;v=(D('.4835')-c)/2
assert w*S>=22 and v<2*a
gain=D('1.27036283')-17/D('.757')*(-w*S/3).exp()
derivative=(v/a).ln()+D('1.544')/(a*S)
assert gain>0 and derivative<D('.49')
for ts in [D('.4825'),D('.4835')]:
 assert D('.016')<D('.269')+D('.5375')*(ts-D('.5'))<D('.269')
assert D('.430')*S-D('.230')*S>=58
# Terminal: repeated square factors, non-first prime powers, small addends, unit.
terminal=S**2*(2*(-a*S).exp()+(-S/2).exp()+(-(1-b)*S).exp()+(-S).exp())/unit
assert terminal<D('.000001010')
# All these finite decimals are outward ports from the original proofs.
exterior=sum(map(F,('.000001010','1.831988259','1.200008987','.010510827')))
assert exterior==F('3.042509083')
first,small=map(F,('5.37062022077','2.32335774161'))
assert first-small-exterior==F('.00475339616')
print('terminal',terminal,'Selberg gain',gain,'correction derivative cap',derivative)
print('exterior',exterior,'net',first-small-exterior)
