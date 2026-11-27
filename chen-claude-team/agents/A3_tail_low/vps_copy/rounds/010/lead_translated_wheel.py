"""Find prime-gap windows certifying Chen representations of all multiples of a modulus."""
from math import gcd
from lead_gap_210_classes import omega

def prime_masks(last,primes):
    odds=range(3,last+1,2)
    def packed(test):
        buf=bytearray((len(odds)+7)//8)
        for i,n in enumerate(odds):
            if test(n):
                buf[i//8] |= 1 << (i%8)
        return int.from_bytes(buf,'little')
    bad=packed(lambda n:omega(n)>2)
    return bad,{p:packed(lambda n:n%p==0) for p in primes}

def first_run(good,length):
    # At bit i the chunk records a consecutive run starting at i.
    used=0
    starts=good
    block=1
    while block<=length:
        if length & block:
            starts &= good >> used
            if not starts:return None
            used+=block
        good &= good >> block
        block*=2
    return (starts&-starts).bit_length()-1

def scan(primes,cap,last,length=927):
    bad,masks=prime_masks(last,primes)
    all_positions=(1<<((last-1)//2))-1
    wins=[]
    def visit(base,remaining,begin):
        if any(base%d==0 for d,s in wins):
            return
        pos=first_run(all_positions^remaining,length)
        if pos is not None:
            wins[:]=[(d,s) for d,s in wins if d%base]
            wins.append((base,3+2*pos))
            return
        for j in range(begin,len(primes)):
            p=primes[j]
            if base*p>cap:break
            visit(base*p,remaining&~masks[p],j+1)
    visit(2,bad,0)
    return sorted(wins)

if __name__=='__main__':
    ps=(3,5,7,11,13,17,19,23,29,31,37,41,43,47,53)
    rows=scan(ps,10**9,30001)
    print('modulus first_odd_offset')
    for d,s in rows:
        assert all(gcd(d,v)>1 or omega(v)<=2 for v in range(s,s+1854,2))
        print(d,s)
