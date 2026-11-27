"""Audit the exact interval joins and the margins in the recorded replays."""

from decimal import Decimal
from fractions import Fraction
from pathlib import Path
import re
from shlex import split

from bounds import I, as_text, log


TABLE_ROW = re.compile(
    r'^\| \\\(([\[\d.,\]]+)\\\) \| (\d+) \| \\\(([\d.]+)\\\) \| \[[^\]]+\]\(([^)]+)\) \|$',
    re.MULTILINE,
)
CELL_ROW = re.compile(r'^\[([\d.]+),([\d.]+)\][^\n]*\n((?:  theta=[^\n]+\n)+)', re.MULTILINE)


def read_log(path):
    raw = path.read_bytes()
    encoding = 'utf-16' if raw[:2] in (b'\xff\xfe', b'\xfe\xff') else 'utf-8'
    return raw.decode(encoding).replace('\r\n', '\n')


def replay_widths(coverage):
    widths = {}
    for line in coverage.splitlines():
        if line.startswith('python -B spectral.py --cover '):
            args = split(line)
            left, right = map(Fraction, args[4:6])
            widths[left, right] = Fraction(args[args.index('--width') + 1])
    return widths


def audit_coverage():
    directory = Path(__file__).resolve().parent
    coverage = (directory / 'COVERAGE.md').read_text(encoding='utf-8')
    endpoints = re.search(r'with \\\(([\d.]+)\\le\\log N\\le([\d.]+)\\\)', coverage).groups()
    left, right = map(Fraction, endpoints)
    published_end = log(4 * 10**18)
    assert I(left).hi < published_end.lo
    assert right == 4600
    expected_count = int(re.search(r'Each of the ([\d,]+) cells', coverage)[1].replace(',', ''))
    count = 0
    minimum = None
    widths = replay_widths(coverage)
    for interval, row_count, margin, filename in TABLE_ROW.findall(coverage):
        start, end = map(Fraction, interval[1:-1].split(','))
        assert start == left and start < end, (left, start, end)
        width = widths[start, end]
        assert width > 0
        logged = {}
        for a, b, lines in CELL_ROW.findall(read_log(directory / filename)):
            key = a, b
            assert key not in logged, (filename, key)
            logged[key] = max(map(Decimal, re.findall(r'net>=(-?[.\d]+)', lines)))
        actual = []
        while left < end:
            endpoint = min(left + width, end)
            actual.append(logged[f'{left:.3f}', f'{endpoint:.3f}'])
            left = endpoint
        assert len(actual) == int(row_count) and min(actual) == Decimal(margin) > 0, (interval, filename)
        minimum = min(minimum, Decimal(margin)) if minimum is not None else Decimal(margin)
        count += len(actual)
    assert left == right and count == expected_count
    a, b = endpoints
    print(f'{count} closed cells with exact joins on [{a}, {b}] and positive logged margins')
    print(f'Smallest logged margin: {minimum:.9f} in the cell normalization')
    lo = as_text(published_end, places=12)
    hi = as_text(published_end, upper=True, places=12)
    print(f'Published Goldbach endpoint: log(4 * 10^18) in [{lo}, {hi}]')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Keep Python assertions enabled.')
    audit_coverage()
