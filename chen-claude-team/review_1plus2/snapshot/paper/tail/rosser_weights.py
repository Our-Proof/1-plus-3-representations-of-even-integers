"""Exact integer certificate for the medium-prime Rosser gaps, u=87/16."""

from math import isqrt

T = 5_000_000
scale = 32                    # grid width h=log(2)/scale
unit = 1 << 58                # fixed-point denominator
lane = 192                    # spacing of packed, nonnegative coefficients
base = 1 << lane


def ceil_div(a, b):
    return (a + b - 1) // b


def build_blocks():
    primes = bytearray([1]) * (T + 1)
    for p in range(2, isqrt(T) + 1):
        if primes[p]:
            primes[p*p::p] = bytes((T-p*p)//p + 1)
    cutoff = T**87
    # J=ceil(scale*log_2(T^u)); T has the odd prime factor 5.
    J = ((T**(87*scale)).bit_length()-1)//16 + 1
    product, K = 1, 0
    for p in range(7, T+1):
        if primes[p]:
            product *= p
            if product**16 >= cutoff:
                break
            K += 1
    blocks = []
    count = 0
    for p in range(7, T+1):
        if not primes[p]:
            continue
        count += 1
        b = (p**scale).bit_length()-1
        if not blocks or blocks[-1][0] != b:
            D, C = [unit]+[0]*K, [0]*(K+1)
            blocks.append((b, D, C))
        divisor = p-2
        # Multiplier t=1/(p-2) is exact before rounding upwards.
        for j in range(K, -1, -1):
            D[j] += ceil_div(D[j]+(D[j-1] if j else 0), divisor)
            C[j] += ceil_div(C[j]+(C[j-1] if j else unit), divisor)
    assert K == 22 and count == 348510
    return J, K, blocks


def gap(J, K, blocks, checked):
    mask = (1 << (lane*J))-1
    ones = mask // (base-1)
    digit_mask = ones*((1<<100)-1)
    up = ones*(unit-1)
    states = [unit,0]
    total = 0
    for b, D, C in reversed(blocks):
        # Floor labels B give true source log/h < B+k; k<=B/b.
        # A true failure may only occur above the threshold f.
        c = max(0,J-3*b)
        f = max(0,J-3*(b+1)-K+1)
        while f < J and f+min(K-1,f//b)+3*(b+1) < J:
            f += 1
        pass_mask = (1 << (lane*c))-1
        sums = [0,0]
        failure = 0
        curr = states
        assert max(D+C).bit_length() < 75  # excludes cross-lane carry in products
        for j in range(K+1):
            sums[0] += D[j]*curr[0]
            sums[1] += D[j]*curr[1]
            suffix = curr[1-checked] >> (lane*f)
            # All digit sums are < J*2^100 < base-1, hence exact modulo base-1.
            failure += C[j]*(suffix % (base-1))
            if j == K:
                break
            # Append one prime. The checked parity requires the source to pass.
            nxt = [curr[1], curr[0]]
            nxt[checked] &= pass_mask
            curr = [(v << (lane*b)) & mask for v in nxt]
            if not any(curr):
                break
        total += ceil_div(failure, unit)
        # Each lane before division is a sum of <=23 terms of bit lengths
        # <100+75, so adding rounding and shifting cannot overflow a 192-bit lane.
        limit = ones*((1<<158)-1)
        assert all(not ((v+up) & ~limit) for v in sums)
        states = [((v+up) >> 58) & digit_mask for v in sums]
    return total


if __name__ == '__main__':
    J,K,blocks = build_blocks()
    print('labels, max degree, blocks, denominator:',J,K,len(blocks),unit,flush=True)
    for name, parity in [('upper',1),('lower',0)]:
        value = gap(J,K,blocks,parity)
        print(name, value, '/', unit, flush=True)
        assert 1_000_000 * value < 392 * unit
