"""Small exact checks of the explicit constructions in PolynomialCovers.md.

These tests do not establish any asymptotic estimate.
"""
from math import gcd, isqrt


def divisors(n):
    low = [d for d in range(1, isqrt(n) + 1) if n % d == 0]
    return low + [n // d for d in reversed(low) if d*d < n]


def is_prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def example(q, residue):
    # Any sufficiently large prime in the required progression will do.
    n = 1 + 24 * (((residue-1) * pow(24, -1, q)) % q + q)
    while not is_prime(n):
        n += 24*q
    assert (n-residue) % q == 0 and n % 24 == 1
    return n


def exact(a, b):
    q, r = divmod(a, b)
    assert not r
    return q


def verify(n, x, y, z, kind):
    assert min(x, y, z) > 0
    assert 4*x*y*z == n*(x*y + x*z + y*z)
    assert sum(w % n == 0 for w in (x, y, z)) == kind


def i4_example():
    """The finite-formula pointwise comparison in Section 6."""
    q = 10938427
    assert all(is_prime(p) for p in (q, 2734607, 16407641))
    assert q + 1 == 4 * 2734607 and 3*q + 1 == 2 * 16407641
    assert 2*q + 1 == 3*5*7*11*13*31*47
    seen = set()
    for e in divisors(2*q + 1):
        if e % 8 != 7:
            continue
        b = -pow(e, -1, q) % q
        assert b and b not in seen
        seen.add(b)
        n = example(q, b)
        C = exact(2*q + 1, e)
        Z = exact(e*n + 1, 4)
        verify(n, C*Z, exact(C*Z, 2*q), n*Z, 1)

    def tau3(m):
        return sum(len(divisors(d)) for d in divisors(m))

    rhs = tau3(q+1) + tau3(3*q+1)
    assert len(seen) == 32 and rhs == 27
    print("I4 classes and comparison value", len(seen), rhs)


def run(limit=1000):
    counts = [0, 0, 0]
    for q in range(5, limit+1):
        if not is_prime(q):
            continue
        for f in divisors(4*q+1):
            if f % 4 != 3 or f >= q:
                continue
            n = example(q, -f)
            x = exact(n+f, 4)
            y = exact(n*x + exact(x*x, q), f)
            z = exact(n*q+x, f)
            verify(n, x, y, n*z, 1)
            counts[0] += 1
        if q % 4 == 3:
            B = (q+1)//4
            ds = divisors(B*B)
            seen = set()
            for D in ds:
                if D > B:
                    continue
                r = (-4*D) % q
                assert r and r not in seen
                seen.add(r)
                n = example(q, r)
                x = exact(B*n + D, q)
                z = exact(B + exact(B*B, D)*n, q)
                verify(n, x, n*B, n*z, 2)
                counts[1] += 1
            assert 2*len(seen) >= len(ds)
        t = 1
        while t**5 < q:
            if (q*t+1) % 4 == 0:
                B = (q*t+1)//4
                assert gcd(B, q) == 1
                ds = divisors(B*B)
                for r in {a % q for a in ds}:
                    fibre = [a for a in ds if a % q == r]
                    assert sum(q <= a <= B for a in fibre) <= 2
                    assert len(fibre) <= 6
                    counts[2] += 1
            t += 1
    print("I1 examples, II2 examples, divisor classes", *counts)


if __name__ == "__main__":
    run()
    i4_example()
