# The largest critical groups on stars and complete graphs

*Research draft, 24 December 2026. Proposed proofs for Question 22 and Conjectures 24 and 25 of Archer, Diaz-Lopez, Glass and Louwsma. Publication priority has not been established.*

## Abstract

How large can the critical group of an arithmetical structure be on a star with $n$ leaves, or on a complete graph on $n$ vertices? The two graphs give the same answers. Write
$$
 a_1=1,\qquad a_{j+1}=a_j(a_j+1).
$$
For $n\ge6$ the largest order is $3a_{n-2}^2$. If the group must be cyclic, the largest order is $a_{n-1}$ for every $n\ge4$. Each extremizer is unique up to permuting the labels in these ranges.

The first bound follows directly from a theorem of Andreas Baeuerle on unit fractions. The cyclic case requires a further argument. Once the group order equals the least common multiple of the leaf labels, cyclicity forces an exact pattern of prime powers. In the only remaining case all the labels must be odd. This caps each reciprocal at one third and allows a stricter estimate on the product.

## 1. The problem and the answer

An arithmetical structure on a connected graph with adjacency matrix $B$ consists of positive integer vectors $d,r$ with $(\operatorname{diag}(d)-B)r=0$ and $\gcd_i r_i=1$. The critical group $K$ is the torsion subgroup of the cokernel of this integer matrix. The two questions concern its order, first with no restriction on the group and then with the extra condition that it be cyclic.

We follow the notation of [Archer, Diaz-Lopez, Glass and Louwsma, Section 4.6](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v31i1p5/pdf/#page=20). The star $S_n$ has $n$ leaves and a center. The complete graph $K_n$ has $n$ vertices in total.

**Theorem.** For either graph the largest possible orders are

| $n$ | unrestricted | cyclic |
|---|---:|---:|
| 2 | 1 | 1 |
| 3 | 3 | 3 |
| 4 | 16 | 6 |
| 5 | 128 | 42 |
| $n\ge6$ | $3a_{n-2}^2$ | $a_{n-1}$ |

In particular the two maxima at $n=6$ are $5292$ and $1806$.

On the star, all maximizing structures have center label $1$ for $n\ge3$. In the ranges of the two conjectures their lists of leaf labels, up to permutation, are respectively
$$
 (a_1+1,\ldots,a_{n-3}+1,3a_{n-2},3a_{n-2},3a_{n-2})\qquad(n\ge6)
$$
and
$$
 (a_1+1,\ldots,a_{n-2}+1,2a_{n-1},2a_{n-1})\qquad(n\ge4).
$$
For the complete graph subtract one from each of these leaf labels. Both constructions were already given by Archer and coauthors. The issue is optimality.

## 2. Two published ingredients

Let $d_1\le\cdots\le d_n$ be the leaf labels, $D$ the center label and $L=\operatorname{lcm}(d_1,\ldots,d_n)$. The kernel equations give
$$
 \sum_{i=1}^n\frac1{d_i}=D,\qquad r_0=L,\qquad r_i=L/d_i.
$$
Conversely, positive leaf labels with integral reciprocal sum give a structure by these formulas. The normalization follows because the numbers $L/d_i$ have greatest common divisor one.

By [Archer et al., Theorem 1 and Section 2.2](https://arxiv.org/pdf/2301.02114#page=2),
$$
 K\oplus(\mathbb Z/L\mathbb Z)^2\cong
 \bigoplus_{i=1}^n\mathbb Z/d_i\mathbb Z,\qquad
 H:=|K|=\frac{\prod_i d_i}{L^2}.                                      \tag{1}
$$
Their clique-star correspondence identifies structures on $K_n$ with those on $S_n$ having $D=1$ and preserves critical groups. Thus a sharp upper bound on the star attained at $D=1$ settles both graphs.

Normalize by putting $\alpha_i=Dd_i$. These integers satisfy
$$
 \sum_i\frac1{\alpha_i}=1,\qquad
 \operatorname{lcm}(\alpha_i)=DL.
$$
This is the bridge to [Baeuerle, *Sharp volume and multiplicity bounds for Fano simplices*, Theorem 3.2](https://d-nb.info/1356353371/34#page=12). We use the unit fraction inequalities in that theorem with parameter $g=1$. Its sequence $t_{1,j}$ is $a_j$ above. With
$$
 F_k(\alpha)=\frac{\prod_i\alpha_i}{\operatorname{lcm}(\alpha_i)^{n-k}}
$$
they give, for $n\ge4$,
$$
 F_{n-1}=D^{n-1}HL\le 2a_{n-1}^2,                                    \tag{2}
$$
and for $n\ge3$,
$$
 F_{n-2}=D^{n-2}H\le
 \begin{cases}
 16&n=4,\\
 128&n=5,\\
 3a_{n-2}^2&\text{otherwise}.
 \end{cases}                                                        \tag{3}
$$
We also use the corresponding **prefix** inequality
$$
 \prod_{i=1}^{n-2}\alpha_i\le
 \begin{cases}
 16&n=4,\\
 128&n=5,\\
 3a_{n-2}^2&\text{otherwise}.
 \end{cases}                                                        \tag{4}
$$
This is a separate input, [Baeuerle, published Proposition 3.10(ii)](https://d-nb.info/1356353371/34#page=18). To check its hypothesis, write $x_i=1/\alpha_i$. These form a decreasing sequence of positive reals with sum one. Each proper residual sum $1-\sum_{i\le j}x_i$ is a positive integer multiple of $\prod_{i\le j}x_i$. Hence they belong to the set $A_1^n$ of that proposition. Its lower bound on $x_1\cdots x_{n-2}$ gives (4).

Inequality (3) proves the unrestricted upper bounds. Equality requires $D=1$. The displayed unrestricted list attains equality for $n\ge6$ and is unique by the same theorem. The smaller lists for $n=3,4,5$ are $(3,3,3)$, $(4,4,4,4)$ and $(2,8,8,8,8)$. For $n=2$, (1) already forces the critical group to be trivial since each $d_i$ divides $L$. This answers Question 22 and proves the bound in Conjecture 24.

## 3. Why the cyclic case has a single obstruction

Suppose $n\ge4$ and $K$ is cyclic. Its exponent is $H$. By (1), $H$ divides $L$, so
$$
 D^{n-1}\frac LH H^2\le 2a_{n-1}^2.
$$
Except when $D=1$ and $L=H$, the integer coefficient of $H^2$ is at least two. It remains to prove the strict bound $L<a_{n-1}$ in this exceptional case.

Assume $D=1$ and $L=H$. For each prime power $\ell^e$ exactly dividing $L$, the $\ell$-primary part on the left of (1) is $(\mathbb Z/\ell^e\mathbb Z)^3$. Uniqueness of the elementary divisors of a finite abelian group gives the following rule.

**Each prime dividing $L$ divides exactly three leaf labels, with its full exponent in all three.**

If $L$ were even, exactly three terms on the left of $\sum_i L/d_i=L$ would be odd, a contradiction. Hence $L$ and all $d_i$ are odd. The same sum then shows that $n$ is odd. All leaf labels are at least three since $D=1$.

Write $m=n-2$. If $d_{n-1}<L$, it is a proper divisor of the odd number $L$, so $d_{n-1}\le L/3$. Therefore
$$
 \prod_{i\le m}d_i=\frac{L^3}{d_{n-1}d_n}\ge3L.
$$
For $n\ge6$, (4) gives $L\le a_m^2<a_{m+1}$. For $n=5$, $3L\le128$ and $L$ is odd, so $L\le41<42$. This disposes of the first case.

If $d_{n-1}=d_n=L$, each prime in $L$ occurs in just one of the first $m$ labels. Those labels are pairwise coprime, and
$$
 \prod_{i\le m}d_i=L,\qquad \sum_{i\le m}\frac1{d_i}=1-\frac2L.          \tag{5}
$$
Since $n$ is odd and $n\ge4$, we have $m\ge3$. We will show that the two equalities in (5), even without pairwise coprimality, force $L<a_{m+1}$.

## 4. The product comparison

**Lemma.** Suppose $x_1\ge\cdots\ge x_m>0$ and $y_i>0$. Suppose every proper initial sum of the $x_i$ is at most the corresponding sum of the $y_i$, while the total sum of the $x_i$ is at least that of the $y_i$. Then $\prod_i x_i\ge\prod_i y_i$, with equality only for identical vectors.

**Proof.** Put $s_j=\sum_{i\le j}(x_i-y_i)$. From $\log t\le t-1$ and summation by parts,
$$
 \log\frac{\prod_i x_i}{\prod_i y_i}
 \ge\sum_i\frac{x_i-y_i}{x_i}
 =\frac{s_m}{x_m}+\sum_{i<m}s_i\left(\frac1{x_i}-\frac1{x_{i+1}}\right)
 \ge0.
$$
The logarithm inequality is strict unless every $x_i=y_i$. $\square$

We record a version of the classical Curtiss bound which will also be useful for other unit fraction problems. Let $g$ be a positive integer, $t_1=g$, $t_{i+1}=t_i(t_i+1)$ and $\beta_i=1/(t_i+1)$. Telescoping and multiplication give
$$
 \sum_{i\le j}\beta_i=\frac1g-\frac1{t_{j+1}},
 \qquad \prod_{i\le j}\beta_i=\frac g{t_{j+1}}.
$$
If $x_i$ are decreasing positive unit fractions of sum strictly below $1/g$, then
$$
 \sum_{i\le j}x_i\le\sum_{i\le j}\beta_i.                            \tag{6}
$$
Indeed, at the first violation the lemma would imply $\prod_{i\le j}x_i\ge g/t_{j+1}$. The positive difference $1/g-\sum_{i\le j}x_i$ is at least $\prod_{i\le j}x_i/g$ by clearing denominators. This contradicts the violation.

Apply (6) with $g=1$ to (5), and put $A=a_{m+1}$. Suppose $m\ge3$ and $L\ge A$. For $1\le i\le m$ set $x_i=1/d_i$. The key is that $x_i\le1/3$. We can redistribute the first three greedy terms into
$$
 (z_1,z_2,z_3)=\left(\frac13,\frac13,\frac{13}{42}\right),
 \qquad z_i=\beta_i\quad (4\le i\le m).
$$
Their sum is still $41/42$. Their product has increased by the factor $13/9$. The first two initial sums dominate those of $x$ by the cap $1/3$, and all later ones dominate by (6).

Now form $y$ by subtracting $1/A$ from the last entry of $z$. The proper initial sums are unchanged and the total sum is $1-2/A\le1-2/L$. Since the product up to the penultimate entry is at most $1/9$, we have
$$
 \prod_{i=1}^m y_i
 = \frac{13}{9A}-\frac{1}{A}\prod_{i<m}z_i
 \ \ge\ \frac{4}{3A}.
$$
In particular the modified last entry is positive. The lemma gives $1/L=\prod_i x_i\ge4/(3A)$, contrary to $L\ge A$. This finishes the exceptional case.

## 5. Equality

If $H=a_{n-1}$, Section 3 and (2) force $D=1$, $L=2H$ and equality in (2). The equality classification in Baeuerle's Theorem 3.2(ii) leaves the asserted cyclic list. The additional partition $(2,6,6,6)$ at $n=4$ has $H=12>L=6$, so cannot give a cyclic group.

For the claimed list, the first $m$ labels $a_i+1$ have product $A$ and are pairwise coprime because $a_j$ is divisible by $a_i+1$ whenever $j>i$. Their reciprocal sum is $1-1/A$. Appending $2A,2A$ therefore gives a structure with center label one. In (1) the two summands of order $2A$ cancel by uniqueness of the elementary divisors. The remaining group is cyclic of order $A$ by coprimality. This proves Conjecture 25, including uniqueness of the maximizing labels. For $n=3$ the order-three example is cyclic.

## 6. Scope of verification

This draft relies on two published results, the critical group decomposition and the inequalities for unit fraction partitions. The argument using elementary divisors and the equality cases is a written proof. The [Lean development](CriticalCyclic.lean) and its [checked goal](CriticalCyclic.tactics) cover the comparison of products, the generalized prefix inequality, and the entire final comparison for (5) from the stated real product-sum inequalities and the cap $x_1\le 1/3$. Lean 4.19 checked these arguments using the standard axioms. The graph and classification steps remain outside the formalization.

As a separate sanity check, [this exact-arithmetic script](critical_groups_check.py) enumerated all sorted labelings for $n=2,3,4,5,6$. The counts were $2,5,20,170,3650$. All the maxima and the uniqueness assertions for $n\ge3$ in this range agree with the proof. A group in (1) is cyclic precisely when no prime divides four leaf labels, which the script tests by taking the gcd of each quadruple.

The argument does not assume or prove the Erdos-Straus conjecture. No independent publication review is claimed.
