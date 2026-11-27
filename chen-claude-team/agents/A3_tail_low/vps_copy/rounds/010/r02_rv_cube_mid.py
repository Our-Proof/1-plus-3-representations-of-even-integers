"""For 2e18<=x<=exp(100), all H>=x/(log x)^3 (up to x)."""
from r02_rv_audit import Q,ld,T19,Xmin,C,T,s,RV,THE,dec
# Symmetric finite theta bounds: Broadbent, Table 14
THE=THE+[(70,Q('2.7930e-12')),(80,Q('2.6108e-12')),(90,Q('2.5213e-12'))]
b=ld(2)[1]
# Use step 0.1, independently directed log bounds, and full width H<=x.
ans=(Q(1),None)
for i in range(420,1000):
    l=Q(i,10); u=l+Q(1,10)
    r=u**3; c=3*ld(u)[1]
    cap=[val for lb,val in THE if l>=lb][-1]
    e=200*r/Xmin+cap*(2*r+1)
    if u+b<T19:e=min(e,200*r/Xmin+Q('1.95e-9')*r)
    A=[val for lb,val in RV if l-c>=lb][-1]
    den=s*(u+b)/(1-e)+16*C*T*(u+b)**2/((l-c)*(l-c+A)*(1-e)**2)
    lower=2*s*s/den/(1+2*r/Xmin)
    if lower<ans[0]:ans=(lower,(l,u,A))
print('H>=x/log^3(x) throughout 2e18<=x<=exp100: density >',dec(ans[0]),'at',ans[1]);assert ans[0]>Q(1,15)
