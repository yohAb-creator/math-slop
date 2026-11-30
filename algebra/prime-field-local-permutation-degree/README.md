# Maximum-degree local permutation polynomials with prime-field coefficients

**Theorem.** Let $q=p^r>3$ be a prime power and let $n\ge 1$. There is a polynomial in $\mathbb F_p[X_1,\ldots,X_n]$ whose restriction to every coordinate line in $\mathbb F_q^n$ is a permutation of $\mathbb F_q$ and whose reduced total degree is exactly $n(q-2)$. This is the largest possible degree.

The coefficient condition concerns the polynomial itself. Its inputs and outputs range over the whole extension field. We give two proofs. The first uses an induction that adds two variables at a time in odd characteristic. The second replaces the addition operation on a suitable subset of the input space. Both use the same test for the top coefficient.

## Lean proof and verification

Start with `FullTheorem`, `UpperBound`, and `Local` in [Proof.lean](Proof.lean). The final theorem, `PrimeFieldLPP.sharp_degree`, proves both attainment and the universal upper bound. The variable `K` ranges over all finite fields with more than three elements, and `n` ranges over all positive integers. In mathlib, `(⊥ : Subfield K)` is the prime subfield. The witness is an actual `MvPolynomial` with coefficients in that subfield. Its evaluation in `K` is bijective on every coordinate line, each individual degree is at most $q-2$, and its total degree is $n(q-2)$.

The formal proof follows the two-variable induction in odd characteristic. In characteristic two it adds one on the binary subcube $\{0,1\}^n$. The interpolation step proves that the weighted moment gives the top coefficient, and uniqueness of reduced interpolation gives the upper bound for arbitrary extension-field coefficients. The separate odd-characteristic switching proof below is included for mathematical review.

To replay with Lean and Lake installed, run these commands from this folder. The project pins Lean 4.19.0 and the matching mathlib revision.

```sh
lake update
lake env lean Proof.lean
```

SchemaTeach returned `verified` for `PrimeFieldLPP.SharpDegreeTheorem` on Lean 4.19.0. The kernel reported exactly `propext`, `Classical.choice`, and `Quot.sound`. The last line of the Lean file prints the same axiom report. To reproduce the SchemaTeach check from this folder, use the following arguments with the local harness launcher.

```text
check --project . --lake lake --lean lean --spec Proof.lean --goal PrimeFieldLPP.SharpDegreeTheorem --tactics Verify.tactics --timeout 240
```

## The coefficient test

Write $K=\mathbb F_q$. A function $F:K^n\to K$ is a *local permutation* if fixing any $n-1$ inputs gives a bijection in the remaining input. Its *reduced polynomial* has degree at most $q-1$ in each variable. To obtain it, interpolate in each coordinate using the point indicators

$$
e_a(X)=1-(X-a)^{q-1},\qquad a\in K.
$$

Uniqueness follows from the univariate root bound applied one variable at a time. In particular, the reduced polynomial has coefficients in $\mathbb F_p$ precisely when $F(x_1^p,\ldots,x_n^p)=F(x_1,\ldots,x_n)^p$. Indeed, applying Frobenius to the coefficients gives another reduced polynomial, whose value at $x^p$ is $F(x)^p$. Uniqueness and bijectivity of Frobenius give the criterion.

The coefficients of $X^{q-1}$ and $X^{q-2}$ in $e_a$ are $-1$ and $-a$, respectively. In a permutation slice the coefficient of $X^{q-1}$ is therefore minus the sum of the elements of $K$, which is zero for $q>2$. This holds for every choice of the frozen coordinates. By uniqueness of interpolation, a reduced local permutation has degree at most $q-2$ in each variable. Its only possible monomial of degree $n(q-2)$ is $\prod_i X_i^{q-2}$. Multiplying the interpolation factors gives its coefficient as

$$
\left[\prod_{i=1}^n X_i^{q-2}\right]F=(-1)^n M(F),
\qquad M(F)=\sum_{x\in K^n}F(x)\prod_{i=1}^n x_i .
$$

Thus it suffices to construct a local permutation commuting with Frobenius for which $M(F)\ne 0$. All sums below are field sums.

## Proof 1. The two-variable induction

**Odd characteristic.** Let $I(x)=x^{q-2}$, so $I(0)=0$ and $I(x)=1/x$ elsewhere. Let $t$ interchange $0$ and $1$ and fix all other field elements. Both are permutations commuting with Frobenius. For each output $a$, put

$$
W_F(a)=\sum_{F(x)=a}\prod_i x_i,\qquad
\Delta(F)=W_F(0)-W_F(1).
$$

Then $M(F)=\sum_a aW_F(a)$ and $M(t\circ F)-M(F)=\Delta(F)$. Once $\Delta(F)\ne0$, at least one of $F$ and $t\circ F$ has the required top coefficient.

To propagate this condition, compute the weighted fibers of $I(y)+I(z)$. Since $I$ is an involution, their weights are

$$
\kappa(s)=\sum_{I(y)+I(z)=s}yz=\sum_{u\in\mathbb F_q}I(u)I(s-u).
$$

At zero, $\kappa(0)=-\sum_{u\ne0}u^{-2}=0$. Indeed, $q-1>2$, so multiplying the index by an element whose square differs from $1$ forces this sum to vanish. For $s\ne0$ the terms at $u=0,s$ vanish. On the remaining terms,

$$
\frac1{u(s-u)}=\frac1s\left(\frac1u+\frac1{s-u}\right).
$$

Each reciprocal sum on the right is $-1/s$, since inversion permutes the nonzero elements and their sum is zero. Hence $\kappa(s)=-2/s^2$.

From an $n$-variable local permutation $F$ commuting with Frobenius form

$$
G_0=F(x)+I(y)+I(z),\qquad
G_1=t(F(x))+I(y)+I(z).
$$

Both commute with Frobenius and are local permutations, since each slice is a translated permutation. Grouping the inputs by the old output $b$ gives $W_{G_0}(a)=\sum_b W_F(b)\kappa(a-b)$. In $G_1$ the weights at $b=0,1$ exchange places. Therefore

$$
\begin{aligned}
W_{G_1}(a)-W_{G_0}(a)&=\Delta(F)\bigl(\kappa(a-1)-\kappa(a)\bigr),\\
\Delta(G_1)-\Delta(G_0)&=\Delta(F)\bigl(\kappa(-1)-2\kappa(0)+\kappa(1)\bigr)\\
&=-4\Delta(F).
\end{aligned}
$$

The multiplier is nonzero in every odd characteristic. At least one branch therefore preserves the condition $\Delta\ne0$. In one variable $F(x)=x$ gives $\Delta=-1$. In two variables $F(x,y)=I(x)+I(y)$ gives $\Delta=\kappa(0)-\kappa(1)=2$. These bases reach every positive arity. The output transposition then gives $M\ne0$ as required.

**Characteristic two (common to both proofs).** The one-variable polynomial $I(X)$ already has degree $q-2$ in every characteristic. For $n\ge2$, let $B=K\setminus\{0,1\}$. Start with $S(x)=\sum_i x_i$ and add $1$ exactly on $B^n$. On a coordinate line the modification either does nothing or translates the free input by $1$ on $B$. Since $B+1=B$, this is a permutation. Frobenius preserves $B$. The bound $\deg S=1<n(q-2)$ gives $M(S)=0$, and the modification contributes $(\sum_{b\in B}b)^n=1$. This is the function in Gutiérrez and Jiménez Urroz's Theorem 4, since $\sum_{j=1}^{q-2}X^j$ is the indicator of $B$ in characteristic two. [Afrika Matematika, §4](https://doi.org/10.1007/s13370-025-01247-3)

## Proof 2. Switching on a subset of the field

We now give an independent proof for odd $p$. The case $n=1$ again follows from $I$, so assume $n\ge2$. The switching principle is elementary. If $D$ is an additive subgroup of $K$, one may replace addition on $D^n$ by any local permutation $D^n\to D$. When all frozen inputs lie in $D$, the original line maps $D$ bijectively to $D$ and its complement bijectively to the complement. The replacement still permutes $D$. Every other line retains its original values. This is the additive case of the switching lemma for subquasigroups. [Krotov, Potapov and Sokolova, §3, Lemma 3](https://arxiv.org/abs/math/0608269)

### Characteristic at least five

First take a maximum-degree local permutation $L$ on $\mathbb F_p^n$. Its existence over the prime field is already a case of Gutiérrez and Jiménez Urroz's Theorem 5, with $b=p-2$. For completeness, the following argument constructs such a seed in any arity. Start with $I$ over $\mathbb F_p$. Given a seed $L$ of arity $m$, put $b=p-2$ and form

$$
H_c(x,y)=(L(x)+I(y)+c)^b,\qquad c\in\mathbb F_p.
$$

Every slice is a permutation since $\gcd(b,p-1)=1$. As a polynomial in the parameter $c$, the top coefficient of the reduced $H_c$ has degree at most $b$. Its coefficient of $c^{b-2}$ is $b(b-1)$ times the top coefficient of $L$. Indeed, in $\binom b2(L+I(y))^2$ only the cross term contains both the old variables and $y$, and $I(y)=y^{p-2}$. Reduction in the input variables preserves this calculation by linearity. The resulting polynomial in $c$ is nonzero and has degree less than $p$, so some $c\in\mathbb F_p$ gives the next seed. [Published seed existence, Theorem 5](https://doi.org/10.1007/s13370-025-01247-3)

For $K=\mathbb F_{p^r}$, replace $S(x)=\sum_i x_i$ on $\mathbb F_p^n$ by $L$. The switching lemma gives local bijectivity. Frobenius fixes the block pointwise and preserves its complement. The moment of $S$ is zero over both fields by the coefficient test. Consequently the moment of the switched function over $K$ equals the nonzero moment of $L$ over $\mathbb F_p$, viewed inside $K$. This proves the claim for every extension in these characteristics.

### Characteristic three with $3\nmid r$

Here $q>3$ implies $r\ge2$. Let $D$ be the kernel of the trace $T(y)=y+y^3+\cdots+y^{3^{r-1}}$ from $K$ to $\mathbb F_3$. Since $T(1)=r\ne0$, this linear map is onto. Thus $D$ is a Frobenius-stable additive subgroup of size $3^{r-1}$ containing $0$ and excluding $1$.

Relabel the inputs by $y_1=I(x_1)$ and $y_j=t(x_j)$ for $j\ge2$. In the $y$ coordinates start with $S=\sum_j y_j$. On $D^n$ replace it by $-y_1+\sum_{j=2}^n y_j$. The new operation permutes every line of the block, so the switching lemma applies. The switch and the input permutations all commute with Frobenius.

In the original $x$ coordinates the baseline is a sum of univariate polynomials, so its top coefficient is zero for $n\ge2$. The change in function value on the block is $-2y_1$. Since both relabelings are involutions, the change in moment factors as

$$
-2\left(\sum_{y\in D} yI(y)\right)
   \left(\sum_{y\in D}t(y)\right)^{n-1}
=-2(|D|-1)\cdot1^{n-1}=2\ne0 .
$$

The first sum counts the nonzero elements of $D$. For the second, the elements of $D$ sum to zero by pairing $y$ with $-y$, and $t$ replaces $0$ by $1$. The final equality uses $3\mid |D|$. This proves the required degree, including over $\mathbb F_9$.

### Characteristic three with $3\mid r$

This is the characteristic-three case of the published Artin–Schreier construction. Here is its verification in the same notation. Choose a root $\beta$ of $Z^3-Z-1$ in an algebraic closure. Since $\beta^3=\beta+1$, three applications of Frobenius fix $\beta$. Thus $\beta\in\mathbb F_{27}\subseteq K$. The set $A=\beta+\mathbb F_3$ is stable under Frobenius and under addition by $1$, and $0\notin A$. [Gutiérrez and Jiménez Urroz, Theorem 2 and its proof in §3](https://doi.org/10.1007/s40840-025-01825-5)

Put $y_j=I(x_j)$ for every $j$. Add $1$ to $\sum_j y_j$ exactly on $A^n$. On a line meeting the block, translating the free input by $1$ permutes $A$, so local bijectivity holds. Frobenius again preserves the operation. In the $x$ coordinates the baseline has zero top coefficient, and the switch contributes $(\sum_{a\in A}a^{-1})^n$ to its moment. To evaluate the sum, take $P(Z)=\prod_{i\in\mathbb F_3}(Z+i)=Z^3-Z$. Then

$$
\sum_{a\in A}a^{-1}=\frac{P'(\beta)}{P(\beta)}=\frac{-1}{1}=-1.
$$

The moment is nonzero. Together with the characteristic-two construction, the cases above complete the second proof.

## What was known

- Gutiérrez and Jiménez Urroz proved maximum degree for all $q>3$ and all $n$ with coefficients allowed in $\mathbb F_q$. In their *Afrika Matematika* paper, Theorem 4 gives an explicit prime-coefficient formula in characteristic two. Theorem 5 gives prime coefficients in every arity when some integer $1<b<p-1$ is coprime to $q-1$. This includes $q=p\ge5$. Theorem 6 gives unrestricted coefficients for every odd $q>3$. [*Permutation and local permutation polynomials of maximum degree*, §4 (2025)](https://doi.org/10.1007/s13370-025-01247-3)
- For odd $q>3$, Theorems 7–8 of the *Afrika Matematika* paper give maximum degree for the authors' prescribed prime-coefficient recurrence in two and three variables. The proof of Theorem 8 explicitly gives $-4$ as the three-variable top coefficient. Immediately afterward they also state the four-variable degree. The identity proved here propagates a difference of weighted fibers for a choice between two branches in every arity. [*Afrika Matematika*, §5, equation (3) and Theorems 7–8](https://doi.org/10.1007/s13370-025-01247-3)
- The same authors explicitly pose the general prime-coefficient existence question in the introduction of their *Bulletin* paper. With $q=p^r$, Theorem 1 covers $p\ge5$, $n<p-1$, and also $n=p-1$ when $r\ge2$. Theorem 2 covers every arity for odd $p$ when $p\mid r$. Their §4 separately conjectures the degree of the prescribed recurrence. The theorem here concerns existence with freedom to choose the polynomial in each arity. [*Local Permutation Polynomials of Maximum Degree Over Prime Finite Fields*, §§1, 3–4 (2025)](https://doi.org/10.1007/s40840-025-01825-5)
- Krotov, Potapov and Sokolova proved the general subquasigroup replacement lemma in 2008. For $p\ge5$, combining that lemma with the published prime-field seed already gives all extensions by the moment calculation above. For $p=3$ and $3\nmid r$, the additional ingredients are the Frobenius-stable trace kernel, the two input relabelings, and the nonzero moment of their switch. [*On reconstructing reducible n-ary quasigroups and switching subquasigroups*, §3, Lemma 3 (2008)](https://arxiv.org/abs/math/0608269)

**Priority.** The sources checked contain the preceding cases and the general switching lemma. We found no earlier source stating the unrestricted prime-coefficient theorem, the $-4\Delta$ induction, or the trace-kernel specialization with its degree calculation. This is a report of the literature search. Priority remains unverified.
