"""Control-flow witness for the saved high-half flag in Gerbicz' tabulated configuration."""
from math import gcd

def check(threshold,residue,left_offset):
    step=1190
    modulus=step*8151
    v=residue*step
    p=v+left_offset
    q=p+1330
    offsets=[i for i in range(threshold-step+1) if gcd(v+i,modulus)==1][:27]
    following=[i for i in range(threshold-step+1) if gcd(v+step+i,modulus)==1][:27]
    mid=offsets[len(offsets)//2+1]
    assert gcd(p*q,modulus)==1 and p%210==139
    assert v<p<v+step<q<v+2*step
    assert p-v in offsets[len(offsets)//2+1:]
    assert v+step+following[-1]<q
    assert q-(v+mid)<threshold
    print(threshold,'residue',residue,'p mod 19#',p%modulus,'left offset',left_offset,
          'saved mid',mid,'guard difference',q-v-mid)

if __name__=='__main__':
    check(1382,27,139)
    check(1352,431,69)
    check(1346,431,69)
