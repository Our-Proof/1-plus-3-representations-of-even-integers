"""Directed integer Buchstab bounds for 4e18 <= N <= 4.01e18, H=3e18."""

from math import isqrt

H = 3 * 10**18
J0 = (H - 2) // 43


def error(d):
    # log d <= 0.7 ceil(log_2 d), including d=1.
    return 8_020_000_000 + 673_680_000 * (d - 1).bit_length()


def rough_lower(cutoff):
    primes = [p for p in range(3, cutoff + 1, 2)
              if all(p % i for i in range(3, isqrt(p) + 1, 2))]

    def upper(d, phi, end):
        total = (J0 + phi - 1) // phi + error(d)
        for i in range(end):
            p = primes[i]
            new_phi = phi * (p - 1)
            if J0 // new_phi <= error(d * p):
                # The lower bound at this and all subsequent children is zero.
                break
            total -= lower(d * p, new_phi, i)
        return total

    def lower(d, phi, end):
        total = J0 // phi - error(d)
        for i in range(end):
            if total <= 0:
                break
            p = primes[i]
            total -= upper(d * p, phi * (p - 1), i)
        return max(0, total)

    return lower(1, 1, len(primes))


if __name__ == '__main__':
    count = rough_lower(3000)
    print(f"3000-rough prime shifts, lower bound: {count}")
    assert count > 2_030_000_000_000_000
