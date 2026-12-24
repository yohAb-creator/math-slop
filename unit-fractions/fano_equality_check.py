"""Check the residue classification in FanoMultiplicity.md for small even indices."""
from itertools import product, combinations_with_replacement
from math import gcd, prod

def factors(g):
    return [p for p in range(3, g + 1, 2)
            if g % p == 0 and all(p % j for j in range(2, p))]

def check(d, g):
    m = d-1
    T, a = g, []
    for _ in range(m-1):
        a.append(T+1)
        T *= T+1
    a.extend([2*T, 4*T, 4*T])
    r = [4*T//b for b in a]
    assert sum(r)*g == 4*T and prod(a) == (4*T)**2 * (2*T*T//g)
    slots = [[z for z in range(g) if z*b % g == 0] for b in a[:-1]]
    norm = set()
    for z in product(*slots):
        vals = [b*t//g - sum(z) for b, t in zip(a, z + (0,))]
        if any(gcd(g, b, h) != 1 for b, h in zip(a, vals)):
            continue
        assert sum(t*h for t, h in zip(r, vals)) == 0
        u = pow(vals[m-1], -1, g)
        z = tuple(t*u % g for t in z)
        x = -z[-1] % g
        assert z == (0,)*(m-1) + ((1-x) % g, -x % g)
        sw = tuple((t-z[-1]*v) % g for t, v in zip(z[:-1] + (0,), r))
        assert sw == (0,)*(m-1) + ((1+x) % g, x)
        norm.add(x)
    assert norm == {x for x in range(g) if gcd(1-4*x*x, g) == 1}
    count = len({min(x, -x % g) for x in norm})
    expected = g
    for p in factors(g):
        expected = expected//p*(p-2)
    assert count == 1 + expected//2
    if d == 2:
        ks = {k for k in range(2*g) if gcd(k*(k+2), 2*g) == 1}
        assert count == len({min(k, (-k-2) % (2*g)) for k in ks})
    return count

for g in range(2, 26, 2):
    print(g, [check(d, g) for d in range(2, 6)
              if (d, g) not in {(3, 2), (3, 4)}])
for g in (2, 4):
    orbits = {min(tuple(sorted((i+c) % g for i in z)) for c in range(g))
              for z in combinations_with_replacement(range(g), 4)
              if sum(z) % g == 1}
    assert sorted(orbits) == [(0,0,0,1)] + ([(0,0,2,3)] if g == 4 else [])
    print("uniform", g, sorted(orbits))
