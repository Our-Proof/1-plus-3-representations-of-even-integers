"""Evaluate the lower bound with each possible additional prime divisor of N."""
from r05_mod3 import certify, prime_list

if __name__ == '__main__':
    skip_base = set(prime_list(31)) - {3}
    for q in [37,41,43,47,53,59,61,67,71,73,79,83]:
        print('extra divisor', q, flush=True)
        certify(skip_base | {q}, 3, [30000], full=True)
