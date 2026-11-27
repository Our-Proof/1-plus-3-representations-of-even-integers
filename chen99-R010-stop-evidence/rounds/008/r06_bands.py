"""Reproduce the external sieve budget on one closed log-N interval."""
import argparse
from decimal import Decimal

import r06_1000 as sieve


# lower, upper, intermediate prime exponent, ordinary upper depth,
# ordinary Selberg depth, conversion depth, four ordinary costs, integration bins
ROWS = (
    (480, 485, '.325', '.492', '.4872', '.4450', '.002605616', 3072),
    (485, 490, '.325', '.492', '.4873', '.4455', '.002546835', 3072),
    (490, 500, '.325', '.492', '.4874', '.4459', '.002622783', 3072),
    (500, 505, '.325', '.484', '.4876', '.4465', '.04824878', 3072),
    (505, 515, '.325', '.484', '.4877', '.4472', '.04824878', 3072),
    (515, 550, '.325', '.484', '.4878', '.4481', '.04824878', 3072),
    (550, 575, '.324', '.484', '.4885', '.4508', '.06561046', 2048),
    (575, 600, '.324', '.484', '.4886', '.4518', '.05978719', 2048),
    (600, 650, '.324', '.484', '.4888', '.450', '.054550002', 1536),
    (650, 700, '.314', '.484', '.488', '.454', '.11016851', 1024),
    (700, 750, '.314', '.474', '.489', '.458', '.05288084', 1024),
    (750, 800, '.314', '.474', '.4895', '.454', '.04486823', 2048),
    (800, 850, '.314', '.474', '.4902', '.4567', '.03678609', 2048),
    (850, 900, '.314', '.474', '.492', '.458', '.06020216', 2048),
    (900, 950, '.314', '.474', '.492', '.460', '.08070501', 2048),
    (950, 1000, '.314', '.474', '.4885', '.4605', '.05896911', 2048),
    (1000, 1450, '.314', '.474', '.489', '.462', '.053145', 2048),
)


def run(row):
    low, high, b, t2, ts, t3, ordinary, boxes = row
    sieve.n = boxes
    fused = {480: '2.374870279', 485: '2.373819429', 490: '2.375802283'}
    cut = '.21' if low in fused else '.205' if low<550 else '.22'
    net = sieve.compute(
        cut, t3, ts, high, ordinary, '0', '0', lower=low,
        small_depth=t2, large_prime=b, triangle=low<=600,
        two_colour=low<=700, mean=low<950, extended=low<600,
        prime_norm=low<550, subtract_lower_primes=low<550,
        regional_norm=low in fused, joint=fused.get(low),
    )
    assert net > Decimal('0.00085'), (low, high, net)
    print(f'{low} <= log N <= {high}, net > {net-Decimal("1e-15")}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('lower', type=int, choices=[row[0] for row in ROWS])
    args = parser.parse_args()
    run(next(row for row in ROWS if row[0] == args.lower))
