"""Check the finite table in FanoVolume.md and the deletion condition at every position."""
from fractions import Fraction
from math import gcd, lcm
from critical_groups_check import partitions


def check(d, g, expected):
    total = surviving = 0
    maximum = 0
    examples = []
    T, prefix = g, []
    for _ in range(d-1):
        prefix.append(T+1)
        T *= T+1
    U = T // g
    expected_winner = tuple(prefix + [T+g, T*(U+1)])
    for a in partitions(Fraction(1, g), d + 1):
        total += 1
        L = lcm(*a)
        assert L % g == 0
        if any(lcm(*a[:i], *a[i+1:]) != L for i in range(len(a))):
            continue
        # The arithmetic upper bound and its equality case also hold
        # before imposing reducedness.
        assert L <= g*U*(U+1)
        if L == g*U*(U+1):
            assert a == expected_winner
        if gcd(g, *a) > 1:
            continue
        surviving += 1
        if L // g > maximum:
            maximum = L // g
            examples.clear()
        if L // g == maximum:
            examples.append(a)
    assert maximum == U * (U + 1)
    assert (total, surviving) == expected
    assert examples == [expected_winner]
    print(d, g, total, surviving, maximum, examples[0])


if __name__ == "__main__":
    # Both are well formed but neither reaches L=24 at index parameter g=2.
    for triple, actual in [((4, 6, 12), 12), ((6, 6, 6), 6)]:
        assert lcm(*triple) == actual < 24
        assert all(lcm(*triple[:i], *triple[i+1:]) == actual for i in range(3))
    for d, pairs in enumerate([[(3, 3), (10, 3), (21, 8), (28, 3), (36, 14)],
                               [(14, 14), (108, 64), (339, 194)], [(147, 147)]], 2):
        for g, expected in enumerate(pairs, 1):
            check(d, g, expected)
