"""Verify the reduced total degree of f_10 over F_7 by coefficient extraction."""

from math import comb

FIELD = range(7)


def combine(a, b):
    """Evaluate t(a^5 + b^5), where t exchanges zero and one."""
    s = (pow(a, 5, 7) + pow(b, 5, 7)) % 7
    return 1 - s if s in (0, 1) else s


def interpolate(values):
    """Read coefficients of sum_b values[b] * (1 - (X-b)^6), lowest first."""
    coefficients = [0] * 7
    for b, value in enumerate(values):
        coefficients[0] += value
        for e in FIELD:
            coefficients[e] -= value * comb(6, e) * (-b) ** (6 - e)
    return [c % 7 for c in coefficients]


def main():
    # Each slice of the binary operation is a permutation. By composition
    # this holds at every arity, giving the individual degree bound of five.
    for a in FIELD:
        if sorted(combine(a, b) for b in FIELD) != list(FIELD):
            raise AssertionError(f"Slice at {a} is not a permutation")

    values = list(FIELD)
    for _ in range(9):
        values = [
            -sum(b * values[combine(a, b)] for b in FIELD) % 7
            for a in FIELD
        ]

    coefficients = interpolate(values)
    if coefficients != [6, 0, 0, 4, 3, 0, 0]:
        raise AssertionError(f"Unexpected residual polynomial: {coefficients}")
    print("B_9 at residues 0 through 6:", values)
    print("B_9 coefficients, constant term first:", coefficients)
    print("Degree-50 coefficient = 0; degree-49 witness coefficient = 3.")


if __name__ == "__main__":
    main()
