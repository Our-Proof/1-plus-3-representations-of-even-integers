"""Exact quotient-sieve counts and rational checks for a sublevel of the linear sieve."""

from fractions import Fraction
from math import factorial, isqrt


def prime_count(n):
    root = isqrt(n)
    points = set(range(1, root + 1)) | {n // i for i in range(1, root + 1)}
    descending = sorted(points, reverse=True)
    counts = {t: t - 1 for t in points}
    for p in range(2, root + 1):
        if counts[p] == counts[p - 1]:
            continue
        before = counts[p - 1]
        for t in descending:
            if t < p * p:
                break
            counts[t] -= counts[t // p] - before
    return counts[n]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    u, v = 1000726541, 1001700097
    points = [u + (v - u) * i // 4 for i in range(5)]
    counts = [prime_count(t - 1) for t in points]
    expected = [50882406, 50894207, 50906062, 50917750, 50929590]
    require(counts == expected, "Prime counts differ")
    for n in (u, v):
        require(all(n % d for d in range(2, isqrt(n) + 1)), "Composite endpoint")
    eps = Fraction(1452, 10**10)
    log_u_lower = Fraction(2072, 100)
    x = Fraction(9, 11)
    require(18 * sum(x**j / j for j in range(1, 42, 2)) > log_u_lower,
            "Insufficient lower bound for 9 log(10)")
    slack = Fraction(v - u, u) / log_u_lower
    coarse = Fraction(counts[-1] - counts[0], v) - slack
    refined = sum(Fraction(counts[i] - counts[i-1], points[i])
                  for i in range(1, len(points))) - slack
    require(coarse > eps and refined > Fraction(116, 100) * eps, "Insufficient residual")
    require(3 / (1 + slack) > Fraction(299, 100), "Insufficient bound for s")
    exp_lower = sum(Fraction(99, 100)**j / factorial(j) for j in range(5))
    require(3 / exp_lower < Fraction(113, 100), "Insufficient bound for h_1")
    print(f"upper endpoints {points}")
    print(f"pi(endpoint-1) {counts}")
    print(f"coarse margin over epsilon = {coarse - eps}")
    print(f"four-bin lower bound = {refined}")


if __name__ == "__main__":
    main()
