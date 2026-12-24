"""Independent small checks for CriticalGroups.md with exact arithmetic.

After removing two copies of the top p-valuation, the p-part of a cyclic
group has at most one positive valuation. Thus no four labels share a prime.
"""
from fractions import Fraction
from math import gcd, lcm, prod
from itertools import combinations


def partitions(residual, count, lo=1):
    """Nondecreasing labels with prescribed sum of reciprocals."""
    p, q = residual.numerator, residual.denominator
    if count == 1:
        if p == 1 and q >= lo:
            yield (q,)
        return
    for first in range(max(lo, q // p + 1), count * q // p + 1):
        for rest in partitions(residual - Fraction(1, first), count - 1, first):
            yield (first,) + rest


def check(n, target):
    maxima = [0, 0]
    examples = [set(), set()]
    total = 0
    for center in range(1, n + 1):
        for labels in partitions(Fraction(center), n):
            total += 1
            order, remainder = divmod(prod(labels), lcm(*labels)**2)
            assert remainder == 0
            cyclic = all(gcd(*four) == 1 for four in combinations(labels, 4))
            for j in range(1 + int(cyclic)):
                if order > maxima[j]:
                    maxima[j] = order
                    examples[j].clear()
                if order == maxima[j]:
                    examples[j].add((center, labels))
    assert tuple(maxima) == target
    if n >= 3:
        for index, records in enumerate(examples):
            assert len(records) == 1 and next(iter(records))[0] == 1
            if index == 1 and n >= 4:
                a, prefix = 1, []
                for _ in range(n-2):
                    prefix.append(a + 1)
                    a *= a + 1
                assert records == {(1, tuple(prefix + [2*a, 2*a]))}
    print(n, total, maxima, examples)


if __name__ == "__main__":
    for n, pair in enumerate([(1, 1), (3, 3), (16, 6), (128, 42), (5292, 1806)], 2):
        check(n, pair)
