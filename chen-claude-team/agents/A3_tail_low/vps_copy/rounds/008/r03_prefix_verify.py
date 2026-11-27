"""Replay the fourth finite interval by segmented trial factorization of odd complements."""
from array import array
import hashlib
import json
from math import gcd, isqrt, prod
from pathlib import Path

rounds = Path(__file__).resolve().parents[1]
H = 4*10**18
first, last = H+2**23+2, H+2**24


def require(test, reason):
    if not test:
        raise ValueError(reason)


def read_certificates():
    anchors, nodes = [], {}
    old_count = 0
    for name in ('001/r08-certificate.json', '007/lead_prefix.json', '008/lead_prefix.json'):
        raw = (rounds/name).read_bytes()
        data = json.loads(raw)
        if 'base' in data:
            require(data['base'] == H, 'bad base')
        if name.startswith('008/'):
            old_count = len(anchors)
        for key, item in data['lucas'].items():
            n = int(key)
            require(str(n) == key and n not in nodes, 'duplicate Lucas node')
            nodes[n] = item
        anchors.extend(data['anchors'])
        print(name, hashlib.sha256(raw).hexdigest())
    require(old_count == 26 and len(set(anchors)) == len(anchors), 'bad anchor list')
    proved = set()
    for n, cert in sorted(nodes.items()):
        if n == 2:
            require(cert == {}, 'bad base prime')
        else:
            require(n > 2 and n % 2, 'invalid primality target')
            g, factors = cert['g'], cert['factors']
            require(all(q in proved and type(e) is int and e > 0 for q,e in factors),
                    'unproved factor')
            require(prod(q**e for q,e in factors) == n-1, 'incomplete factorization')
            require(pow(g, n-1, n) == 1, 'wrong Fermat residue')
            for q,e in factors:
                require(gcd(pow(g, (n-1)//q, n)-1, n) == 1, 'Lucas order too small')
        proved.add(n)
    require(all(2 < p < H and p in proved for p in anchors), 'unproved anchor')
    print('anchors, proved nodes', len(anchors), len(proved))
    return anchors, old_count


def odd_prime_divisors(bound):
    return [n for n in range(3, bound+1, 2)
            if all(n%d for d in range(3, isqrt(n)+1, 2))]


def factor_block(start, end, divisors):
    # Numbers are odd and positive. Strip p repeatedly, thus counting squares twice.
    rest = array('I', range(start, end+1, 2))
    count = bytearray(len(rest))
    for p in divisors:
        if p*p > end:
            break
        offset = ((-start * ((p+1)//2)) % p)
        for i in range(offset, len(rest), p):
            v = rest[i]
            while v % p == 0:
                v //= p
                count[i] += 1
            rest[i] = v
    for i, v in enumerate(rest):
        count[i] += v > 1
    return count


def small_factors(n):
    primes = []
    for q in range(3, isqrt(n)+1, 2):
        while n % q == 0:
            primes.append(q)
            n //= q
    if n > 1:
        primes.append(n)
    return primes


def verify():
    anchors, old_count = read_certificates()
    divisors = odd_prime_divisors(isqrt(last-min(anchors)))
    stride = 65536
    used = [0, 0, 0]
    rescued = []
    prime = bytes(int(i == 1) for i in range(256))
    semiprime = bytes(int(i == 2) for i in range(256))
    for lo in range(first, last+1, 2*stride):
        hi = min(last, lo+2*(stride-1))
        width = (hi-lo)//2+1
        start, end = lo-max(anchors), hi-min(anchors)
        counts = factor_block(start, end, divisors)
        missing = int.from_bytes(bytes([1])*width, 'little')
        for idx, p in enumerate(anchors):
            offset = (lo-p-start)//2
            vals = counts[offset:offset+width]
            require(len(vals) == width, 'invalid segment endpoints')
            for k, table in ((1, prime), (2, semiprime)):
                selected = missing & int.from_bytes(vals.translate(table), 'little')
                used[k] += selected.bit_count()
                missing ^= selected
                if idx >= old_count:
                    while selected:
                        first_bit = selected & -selected
                        shift = first_bit.bit_length()-1
                        require(shift % 8 == 0, 'invalid byte index')
                        n = lo+2*(shift//8)
                        factors = small_factors(n-p)
                        require(len(factors) == k and prod(factors) == n-p, 'invalid rescue')
                        rescued.append((n-H, H-p, factors))
                        selected ^= first_bit
            if missing == 0:
                break
        require(missing == 0, 'uncovered target in block starting '+str(lo))
    require(sum(used) == (last-first)//2+1 == 2**22, 'incorrect interval size')
    print('first, last, targets, count by complement', first, last, sum(used), used[1:])
    for row in sorted(rescued):
        print('old-anchor miss: offset, anchor displacement, complementary primes', *row)


if __name__ == '__main__':
    verify()
