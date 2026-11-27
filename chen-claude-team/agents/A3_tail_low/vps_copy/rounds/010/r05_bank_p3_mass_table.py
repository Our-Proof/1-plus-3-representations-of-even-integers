"""Unweighted outward per-r-group first and repeated prime-power θ/h masses.
Fixed ordinary/artificial wheel through29, N∈[4e18,4.01e18],h=floor(N/8).
TSV columns: r lower inclusive, upper exclusive, first θ/h at scale 1e15,
all higher-power θ/h at same scale, upper prime count. No charge weights.
"""
from r05_bank_p3_long import *
SCALE=10**15
Y=1<<24
print('# root_theta_over_h_lower',ROOT,'scale',SCALE,'Y',Y,flush=True)
print('lo\thi\tfirst_upper\trepeated_upper\tprime_count_upper',flush=True)
for l,u in zip(B,B[1:]):
    if l>=Y:break
    hi=u-1;assert hi<Y
    if hi<=TOP:
        pp=PS[bisect_left(PS,l):bisect_right(PS,hi)];cnt=len(pp)
        if not cnt:continue
        w=F(sum(ceilq(F(PIS,p-1)) for p in pp),PIS)
    else:
        cnt=min(hi-l+1,pi(hi)[1]-pi(l-1)[0]);w=F(cnt,l-1)
    first=w*cap_group(l,hi,1)
    rep=F(0)
    if hi<=100000:
        a=2
        while l**a<=hm:
            ww=F(sum(ceilq(F(PIS,(p-1)*p**(a-1))) for p in pp if p**a<=hm),PIS)
            if ww:rep+=ww*cap_group(l,hi,a)
            a+=1
    else:
        # Odd p, all r odd; each class hits ≤h/(2r^a)+1 points. Use
        # exact upper bound on number powers at l and geometric sum.
        a=2
        while l**a<=hm:a+=1
        rep=LU*cnt*(F(1,2*l*(l-1))+F(a-2,h))
    print(l,u,ceilq(first*SCALE),ceilq(rep*SCALE),cnt,sep='\t',flush=True)
