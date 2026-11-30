# Littlewood multiples of four Newman quadrinomials

Can a four-term polynomial with coefficients 0 and 1 divide a polynomial in which **every** coefficient is $+1$ or $-1$? A polynomial of the latter kind is called a *Littlewood polynomial*. A *Newman quadrinomial* has constant term 1 and exactly three other nonzero terms, all with coefficient 1. Divisibility here is in the integer polynomial ring.

Drungilas, Jankauskas, Junevičius, Klebonas and Šiurys proved that every Newman quadrinomial of degree at most 15 has a Littlewood multiple, with four possible exceptions up to reciprocation. Table 1 gives the first possible degree for each exception. Junevičius’s 2025 dissertation still lists the same four cases as unresolved. [Original paper, Theorem 3 and Table 1](https://arxiv.org/pdf/1801.07179v2#page=4) · [2025 dissertation, Table 2.1](https://talpykla.elaba.lt/elaba-fedora/objects/elaba:223900225/datastreams/MAIN/content#page=23)

**Result.** We give explicit Littlewood multiples attaining all four lower bounds in Table 1 of Drungilas et al. Together with their Theorem 3, this proves that every Newman quadrinomial of degree at most 15 divides a Littlewood polynomial.

| Divisor | Minimum degree of a Littlewood multiple |
| --- | ---: |
| $1+x^{10}+x^{14}+x^{15}$ | 10,921 |
| $1+x^{10}+x^{12}+x^{15}$ | 32,765 |
| $1+x^4+x^{12}+x^{15}$ | 31,681 |
| $1+x^6+x^8+x^{15}$ | 32,765 |

Reversing the coefficients of both factors reverses the coefficients of their product and preserves the Littlewood property. Thus the same minima hold for the four reciprocal divisors as well.

## What was known

Dubickas and Jankauskas gave the modular degree restriction, a construction with product coefficients in $\{1,3\}$ for Newman quadrinomials, and an algorithm to search for quotients of bounded height. Their Theorem 7 also produces Littlewood multiples for certain sign patterns. Its argument uses two positive and two negative terms in $P(x)$ or $P(-x)$. Here every $P$ has four positive terms, and $P(-x)$ has three positive terms and one negative term. Reversal preserves this imbalance. [Dubickas and Jankauskas (2009), Theorem 7, Lemma 8 and Algorithm 14](https://doi.org/10.1090/S0025-5718-08-02138-8)

Drungilas et al. reported that their searches stopped on the four divisors in Table 1. Their example attaining degree 32,765 in §6 has divisor $1+x^8+x^{10}+x^{15}$. The two entries above with the same degree have different divisors. The later paper by Idris and Sac-Épée studies three polynomials of degrees 9 and 10 from Table 3. [Drungilas et al. (2018), §6](https://arxiv.org/pdf/1801.07179v2#page=10) · [Idris and Sac-Épée (2026), §3](https://arxiv.org/abs/2607.15520)

## Why these degrees are minimal

Fix a divisor $P$ from the table. A Littlewood polynomial of degree $n-1$ reduces modulo 2 to $S_n=1+x+\cdots+x^{n-1}$, because both possible signs become 1. If $P$ divides the integer polynomial, its reduction must divide $S_n$ in $\mathbb F_2[x]$.

Start with $r_0=0$ and compute $r_{j+1}=(x r_j+1)\bmod P$ over $\mathbb F_2$. By induction, $r_j$ is the remainder of $S_j$. The first positive returns to zero, in table order, occur at 10,922, 32,766, 31,682 and 32,766. Subtracting one gives the lower bounds. The checker recomputes the remainders successively, testing every smaller positive length.

## How the multiples were constructed

At the first permitted length $n$, divide $S_n$ by $P$ over $\mathbb F_2$. Any integer quotient must reduce to this binary quotient. Set its even coefficients to zero and give each odd coefficient an initially undetermined sign, $+1$ or $-1$. This choice restricts the search, but any successful assignment gives an integer quotient $Q$.

Since $P$ has four terms, each coefficient of $PQ$ is the sum of at most four entries of $Q$. Its parity is odd by construction, so exactly one or three nonzero entries contribute. A single contribution already works. Three contributions sum to $+1$ or $-1$ exactly when their signs are not all equal. This leaves a finite sign-assignment problem. Flipping signs to repair equal-sign triples produced a quotient for each row.

## Exact certificates

The [Lean proof and four quotients](Proof.lean) encode each quotient using two hexadecimal integers. Bit $i$ of the positive mask places $+1$ at $x^i$, bit $i$ of the negative mask places $-1$, and a position in neither mask has coefficient zero. The masks give the actual polynomials; no search is needed to reproduce the results.

Run `python verify.py` from this folder. The [Python checker](verify.py) multiplies the four quotients by their divisors over the integers, tests every output coefficient, and independently computes the lower bounds modulo 2. With Lean 4.19.0, `lean Proof.lean` checks the four existence certificates. The SchemaTeach goal is `Littlewood15.FourCases` and its tactic is in [Proof.tactics](Proof.tactics).
