# Unit fractions and sharp bounds

How much can the denominators of a sum of unit fractions tell us? The first three papers use the small remainder left by an initial segment of the sum to bound a graph invariant and two lattice invariants. The fourth asks how many residue classes can be covered by formulas for an Egyptian fraction.

These are **research drafts for review**. Each paper identifies the published results it uses, the parts checked by Lean, and the remaining written arguments. Priority has not been established. The Erdős–Straus conjecture remains open.

## The four papers

For the first three papers, set $t_{g,1}=g$ and $t_{g,j+1}=t_{g,j}(t_{g,j}+1)$. Write $a_j=t_{1,j}$.

1. [The largest critical groups on stars and complete graphs](CriticalGroups.md). On a star with $n$ leaves and a complete graph on $n$ vertices, the proposed maximum order is $3a_{n-2}^2$ for $n\ge6$. With cyclicity imposed it is $a_{n-1}$ for $n\ge4$. The paper treats [Archer et al., Question 22 and Conjectures 24–25](https://arxiv.org/pdf/2301.02114#page=18).
2. [The sharp multiplicity bound for Fano simplices of even index](FanoMultiplicity.md). For even index $g$ in dimension $d\ge2$, the proposed maximum is $2t_{g,d-1}^2/g$ outside the two exceptions $(d,g)=(3,2),(3,4)$. The paper addresses [Bäuerle's Conjecture 1.3](https://d-nb.info/1356353371/34#page=4) and describes the equality cases.
3. [The maximum volume of a Fano simplex of multiplicity one](FanoVolume.md). For index $g$ in dimension $d\ge2$, put $U=t_{g,d}/g$. The proposed maximum normalized volume is $U(U+1)$, with a unique maximizing simplex up to lattice isomorphism. This is the question in [Bäuerle, Remark 4.5](https://link.springer.com/article/10.1007/s10801-024-01366-3).
4. [How many prime classes can finitely many Egyptian fraction formulas cover?](PolynomialCovers.md) For each prime $q>3$, count classes $b$ for which finitely many rational formulas solve $4/n=1/X+1/Y+1/Z$ on all sufficiently large primes $n\equiv1\pmod{24}$, $n\equiv b\pmod q$. Summing these counts with weight $1/q$ up to $Z$ gives order $\log Z$ for Type I and $(\log Z)^2$ for Type II or both together. The finite-list hypothesis is essential to the proof. See [Dahan, Section 7](https://arxiv.org/pdf/2608.24035v2#page=45).

## What is checked

[CheckUnitFractions.lean](CheckUnitFractions.lean) assembles the four precise propositions and prints their axioms. Each module ends with its goal definition. The companion `.tactics` files contain the short proof terms used to submit those goals to SchemaTeach. The modules contain the proofs of the supporting lemmas.

| Lean source | Scope of the formal check | Independent finite tests |
| --- | --- | --- |
| [CriticalCyclic](CriticalCyclic.lean) | Prefix and product comparisons, including the odd-denominator estimate | [Small stars and complete graphs](critical_groups_check.py) |
| [FanoMultiplicity](FanoMultiplicity.lean) | The residual inequality and forced equality under the stated prefix and parameter bounds | [Equality parameters](fano_equality_check.py) |
| [FanoVolume](FanoVolume.lean) | The large-prefix estimate and the numerical triangle bound, including the two extra endpoints at index two | [Small unit-fraction partitions](fano_volume_check.py) |
| [PolynomialCovers](PolynomialCovers.lean) | The three-divisor argument and one finite probability reweighting step | [Explicit formulas, divisor classes and the 32-class example](polynomial_cover_check.py) |

The graph and lattice correspondences, the classifications, the passage from a finite list to congruence tests, and the full asymptotic estimates are written proofs. The finite tests check examples and edge cases. [Verification metadata](verification.json) records the goals, toolchain, axioms and source hashes.

## Reproduce the checks

From this directory, use Python 3.10 or newer with the standard library, Git and Lean via elan. The project pins Lean 4.19.0 and a matching Mathlib revision. The first two commands download dependencies and their compiled cache.

```sh
lake update
lake exe cache get
lake env python check_unit_fraction_papers.py
```

Use `python3` where that is the name of the Python interpreter. The [runner](check_unit_fraction_papers.py) runs the finite checks, compiles the modules in a temporary directory and prints the four axiom lists. A successful run ends with `Finite tests and all four Lean goals passed.` The recorded run used only `propext`, `Classical.choice` and `Quot.sound`.

If a Lean 4.19.0 environment already has the pinned Mathlib build on `LEAN_PATH`, the runner can also be invoked directly with `python check_unit_fraction_papers.py`. Each Python test runs separately without Lean.
