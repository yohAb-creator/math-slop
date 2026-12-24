# How many prime classes can finitely many Egyptian fraction formulas cover?

*Research draft, 24 December 2026. A proposed answer to the finite-formula version of a question of Dahan. This is a written proof with selected Lean checks. Priority and independent peer review remain open.*

## 1. A sharp distinction between two kinds of formulas

Fix a prime $q>3$ and a nonzero residue $b\bmod q$. Consider all primes
$$
 n\equiv1\pmod{24},\qquad n\equiv b\pmod q.
$$
A solution of
$$
 \frac4n=\frac1X+\frac1Y+\frac1Z
$$
in positive integers has **Type I** if exactly one denominator is divisible by $n$, and **Type II** if exactly two are. Clearing denominators forces at least one multiple, while three would give a sum at most $3/n$.

Say that a class is **covered** if there is a finite list of triples of rational functions in $\mathbb Q(n)$ such that, at every sufficiently large prime of the class, at least one triple evaluates to a solution. The list may depend on $(q,b)$, with no bound on its length, degrees or coefficients. The choice of a member may depend arbitrarily on $n$. Let $\rho_I(q)$ count the nonzero classes covered using Type I alone, $\rho_{II}(q)$ the analogous count for Type II, and $\rho(q)$ the count allowing either type on each input.

**Theorem 1.** As $Z\to\infty$,
$$
 \sum_{3<q\le Z}\frac{\rho_I(q)}q\asymp\log Z,\qquad
 \sum_{3<q\le Z}\frac{\rho_{II}(q)}q
 \asymp\sum_{3<q\le Z}\frac{\rho(q)}q\asymp(\log Z)^2.
$$
Here and below sums over $q$ are over primes. For each lower bound a single triple per class suffices.

[Dahan, Section 7](https://arxiv.org/pdf/2608.24035v2#page=45) asks whether other single-prime systems from the Type I branch can exceed the quadratic logarithmic scale. His [Proposition 4.34 and discussion](https://arxiv.org/pdf/2608.24035v2#page=36) address a specific Type II system. Theorem 1 treats any finite collection of rational formulas on the original class, including arbitrary finite refinements into progressions. It leaves open systems requiring infinitely many formulas at fixed $q,b$, or coverage only up to a finite cutoff depending on $q$.

The key step proves that a covering list must contain a test of modulus at most $Cq$ for an absolute $C$. This remains true even if the other moduli and the length of the list are arbitrarily large. The extra logarithm in Type II comes from a divisor of a square.

## 2. The elementary tests

Write $W(u)=\prod_{\ell^e\parallel u}\ell^{\lceil e/2\rceil}$, so $u\mid X^2$ exactly when $W(u)\mid X$. All parameters in the table are positive integers. Ratios $a:c$ and $a:d$ are reduced. The letter $M$ denotes the modulus of a single test. Split a row having more than one possible residue into individual residues modulo $M$.

| Type | Conditions | $M$ |
|---|---|---|
| I1 | $4W(u)\mid n+f,\quad f\mid4u+1$ | $4W(u)$ |
| I2 | $4ac\mid n+f,\quad f\mid an+c$ | $4acf$ |
| I3 | $4W(D)\mid n+f,\quad f\mid n^2+4D$ | $4W(D)f$ |
| I4 | $4ad\mid en+1,\quad e\mid a+d$ | $4ad$ |
| II1 | $4ad\mid n+e,\quad e\mid a+d$ | $4ad$ |
| II2 | $Q=4B-1,\quad Q\mid n+4D,\quad D\mid B^2$ | $Q$ |
| II3 | $4W(u)\mid n+f,\quad f\mid n+4u$ | $4W(u)f$ |

These are the seven polynomial families of [Elsholtz and Tao, Proposition 1.9 and Section 10](https://arxiv.org/pdf/1107.1010#page=8) in divisor notation. See also [Salez, Proposition 3](https://arxiv.org/pdf/1406.6307#page=6). We supply the reduction since the order of the quantifiers matters.

**Lemma 2.** A finite list of formulas covering a class gives a finite list of these tests covering all sufficiently large primes there, respecting the types.

Discard triples that work only finitely often. Each remaining rational function is a polynomial. Indeed after polynomial division, clear the fixed coefficient denominators of the polynomial part. The resulting proper remainder is integral at infinitely many primes and tends to zero, so vanishes identically. The fraction equation holds identically too. A denominator polynomial is divisible by the input prime at all sufficiently large integral evaluations exactly when its constant term is zero. This follows by reducing after clearing its coefficient denominators. Thus each surviving triple has a fixed type.

### Type I

Write the denominators as $X,Y,nZ$ with $X\le Y$ eventually. Throughout this reduction claims of integrality refer to sufficiently large successful prime inputs of the triple. Since $n/4<X\le2n/3$, $X$ is linear. Put
$$
 D=4XY-n(X+Y),\qquad DZ=XY.
$$
We have $n\mid4Z-1$ by the equation modulo $n$, so $Z$ is nonconstant. Also $D(0)\ne0$. Both over $\mathbb Q[n]$ and at the successful prime inputs, $D\mid XY$ and $D\mid n(X+Y)$ imply $D\mid X^2,Y^2$ since $D$ is coprime to $n$.

If $Y$ is linear, $D$ has degree at most one. A positive constant is impossible since
$$
 (4X-n)(4Y-n)=n^2+4D
$$
would factor a quadratic without real roots into linear factors. Thus $D$ is linear and proportional to both $X$ and $Y$. Write $X:Y=a:d$. The polynomial $Z$ is linear and $e=(4Z-1)/n$ is a fixed positive integer since $4Z(0)=1$. The equations give
$$
 X=\frac{(a+d)Z}{de},\qquad Y=\frac{(a+d)Z}{ae}.
$$
Here $e$ is coprime to $Z$, so $e\mid a+d$. Coprimality of $a,d$ gives $ad\mid Z$. This gives I4.

If $Y$ has higher degree, $n/X$ tends to four by the fraction equation. Indeed $n/Y$ and $1/Z$ both tend to zero. Thus $f=4X-n$ is a fixed positive integer. Put $u=X^2/D$. Since $X$ is linear, $u$ is a constant multiple of $X^j$ for $j=0,1,2$. Now
$$
 fY=nX+D,\qquad fZ=nu+X.
$$
In particular $f\mid 4u+1$ since $\gcd(f,n)=1$. For $j=0$ this gives I1. For $j=1$ write $u/X=a/c$ in lowest terms. Integrality of $u,D$ gives $ac\mid X$, and $f\mid4u+1$ yields $f\mid an+c$, giving I2. For $j=2$ the number $D$ is constant and $fY=nX+D$ gives I3.

### Type II

Write the denominators as $X,nY,nZ$. Then $n/4<X\le n/2$, so $X$ is linear. The polynomials $Y,Z$ cannot both be constant, since then $X$ would be a fixed proper rational multiple of $n$, impossible at arbitrarily large prime inputs.

If one of the two is constant, interchange $Y,Z$ if necessary so that $Y=B$ is constant. Put $Q=4B-1$. We have
$$
 (QX-Bn)(QZ-B)=B^2 n .
$$
The second factor is nonconstant. The first is a positive constant $D$, which divides $B^2$ by evaluating at arbitrarily large successful primes. Since $4B\equiv1\bmod Q$ this gives II2.

Otherwise both $Y,Z$ diverge, so $f=4X-n$ is a fixed positive integer. We have
$$
 (fY-X)(fZ-X)=X^2,\qquad \frac fX=\frac1Y+\frac1Z .
$$
Both factors are positive. If both are linear they are proportional to $X$, hence $Y:Z=a:d$ is constant. As in Type I, now using $\gcd(X,f)=1$, we get $f\mid a+d$ and $ad\mid X$, giving II1 with $e=f$. Otherwise one factor is a positive constant $u$, giving $u\mid X^2$ and $f\mid n+4u$, hence II3.

In the rows with two congruences their moduli are coprime whenever the test holds at a sufficiently large prime. For example in I3 any prime dividing $W(D)$ and $f$ would divide $n$. No uniform integrality on the entire original class was used in this reduction. $\square$

## 3. Removing the tests that cannot see the prime $q$

Prescribe $n$ to be a square unit locally at every prime except $q$, with $n\equiv1\bmod24$ and $n\equiv b\bmod q$. For a finite list, only residues up to the powers in its moduli and in $24q$ matter. The Chinese remainder theorem and Dirichlet's theorem realize each such choice by infinitely many primes. The square restrictions at 2 and 3 are automatic from $n\equiv1\bmod24$.

**Lemma 3.** Every test meeting this set of choices has $q\mid M$.

Suppose otherwise. All shifts $F=f,e$ occurring in the corresponding rows are $3\bmod4$. If $4h\mid n+F$ or $4h\mid Fn+1$ then each odd prime $\ell\mid h$ has $(-F/\ell)=1$, so $(\ell/F)=1$ by quadratic reciprocity. Here the symbol with composite odd denominator is the Jacobi symbol. If $2\mid h$, then $F\equiv7\bmod8$, again giving $(2/F)=1$.

* In I1 this gives $(u/f)=1$, incompatible with $f\mid4u+1$.
* In I2 it gives $(ac/f)=1$, whereas $an\equiv-c\bmod f$ and the local squares give $(ac/f)=-1$.
* In I3 we would have $(D/f)=1$, incompatible with $f\mid n^2+4D$.
* In I4 and II1 it gives $(ad/e)=1$, incompatible with $a\equiv-d\bmod e$.
* In II2 each prime factor of $B$ has positive symbol at $Q=4B-1$ by the same reciprocity calculation. Thus $(D/Q)=1$, whereas $n\equiv-4D\bmod Q$ gives $(n/Q)=-1$.
* In II3 the contradiction is $(u/f)=1$ and $n\equiv-4u\bmod f$.

This proves the lemma. The I3 argument actually precludes $q\nmid W(D)$ even if $q\mid f$, since the square needed modulo $f$ is already $n^2$. $\square$

## 4. Counting tests with the same auxiliary modulus

Write
$$
 m=\frac{M}{\gcd(M,24q)},\qquad M=c_0 q m,\quad c_0\mid24,
$$
where the second identity uses Lemma 3. For fixed $q,b$, let $A(m)$ count the compatible tests from all seven rows, split into individual residue classes as in Section 2. Count a parameter choice only once. Duplicates in a list are irrelevant. We write $\tau$ for the number of divisors and $\omega$ for the number of distinct prime factors.

**Lemma 4.** For each fixed positive integer $k$ there is an exponent $C_k$ such that, uniformly in $q,b$ and $Y\ge1$,
$$
 \sum_{Y\le m<2Y} A(m)^k\ll_k Y(\log(2Y))^{C_k}.                    \tag{1}
$$

In I2, I3 and II3 a fixed $M$ determines the factors in the displayed modulus up to at most a fixed power of $\tau(M)$. For fixed $W(D)=s$ there are $2^{\omega(s)}$ choices of $D$, since each positive valuation of $s$ gives two possible exponents. The quadratic in I3 has at most $2^{\omega(f)}$ roots modulo the odd $f$, since the roots are units and simple modulo each prime. The linear conditions have at most one solution per compatible parameter choice. Since $\tau(M)\ll\tau(m)$, these rows satisfy (1) by the usual divisor moment estimate. For completeness, $\sum_{m\le Y}\tau(m)^j/m\ll_j(\log(2Y))^{2^j}$ follows by bounding the sum by the Euler product through $Y$ and using Mertens' theorem.

### Small auxiliary moduli

First take $m\le q^{1/10}$ and $q$ sufficiently large. Then $q$ divides $M$ exactly once.

In I1, $W(u)=qs$ with $s\le6m$. Thus $u=q^i d$, where $i=1,2$ and $d\mid s^2$. All prime factors of $d$ have positive symbol at $f$ by Section 3. If $i=2$, then $(u/f)=1$, a contradiction. For $i=1$ write
$$
 f g=4qd+1,\qquad f\equiv-b,\qquad g\equiv-b^{-1}\pmod q.
$$
At least one factor is at most $\sqrt{4qd+1}<q$. In each orientation its residue determines it. This gives at most two choices per $d$.

In I4 and II1 interchange $a,d$ if necessary so $a=qA$, $d=B$, $AB\le6m$. Now $e\mid Aq+B$ with $e\equiv-b^{-1}$ or $-b\bmod q$ according to the row. Both $e$ and its complementary factor have prescribed nonzero residues, and one is smaller than $q$. Again there are at most two choices per pair.

It remains to bound the multiplicity in II2. Here $4B=qt+1$ with $t=c_0m\le24m$, and $D\mid B^2$ is in one specified nonzero residue modulo $q$. We prove a bound of six, sufficient for (1).

**Three-divisor estimate.** If $q\le a<b'<c\le B$ are three divisors of $B^2$ in the same residue modulo $q$, then $q\le t^5$.

Indeed write $b'=a+qi$ and $c=b'+qj$ with $i,j>0$. The identity
$$
 j b' c + i a b' = (i+j)ac + q^2ij(i+j)
$$
shows after multiplication by $B^2$ that $ab'c\mid B^2 q^2 ij(i+j)$. Each of the other three terms contains two divisors and the missing one divides $B^2$. Since $(q,B)=1$, we can cancel $q^2$ inside the divisibility. Also $i+j\le t$ because $B\le qt$. Hence
$$
 q^3\le ab'c\le B^2ij(i+j)\le q^2 t^5.
$$
In the present range $t^5<q$ for all sufficiently large $q$. At most two such divisors lie between $q$ and $B$, and at most one is below $q$. The involution $D\mapsto B^2/D$ sends the larger divisors into the smaller range in a single residue class, proving the bound of six. All small-modulus counts are therefore bounded by a fixed power of $\tau(m)$ times an absolute constant.

### Large auxiliary moduli

For the remaining part of $Y\le m<2Y$ we have $q\le(2Y)^{10}$. Bounded small primes $q$ omitted earlier may be included here by changing constants.

In I1 write $u=d v^2$ with $d$ squarefree. Then $dv=W(u)=c_0qm/4$. Remove one factor $q$ from either $d$ or $v$. In I4 and II1 remove one factor $q$ from one of the two factors in $ad$. Thus, apart from the bounded choices of $c_0$ and orientation, the counts in these rows are bounded by sums over $UV=c_0m/4$ of the respective divisor functions
$$
 \tau(4qUV^2+1),\quad \tau(4q^2UV^2+1),\quad \tau(qU+V).
$$
We may drop squarefreeness and retain $\gcd(qU,V)=1$ in the last expression. In II2 the number of choices is at most $\tau(B^2)\le\tau(c_0qm+1)^2$.

Here is a uniform moment estimate for these expressions. For fixed $L,j$ and $1\le N\le Y^L$ with $Y\ge2$,
$$
 \tau(N)^j\ll_{L,j}\sum_{\substack{d\mid N\\d\le Y^{1/4}}}\tau(d)^{C(L,j)}.       \tag{2}
$$
There are at most $4L$ prime occurrences above $Y^{1/4}$. Group the others successively into products at most $Y^{1/4}$, closing a group only when the next prime will not fit. Each two consecutive groups have product exceeding $Y^{1/4}$, so there are at most $8L+1$ groups. Use submultiplicativity of $\tau$ and bound every group by the one with the most divisors. This proves (2), with $d=1$ available for an empty list.

All the arguments above are bounded by a fixed power of $Y$, enlarging constants at bounded $Y$. Split $U,V$ into dyadic intervals and sum first over the longer one, of length $H\gg\sqrt Y$ before any product restriction. At fixed other variable the congruence that $d$ divide the argument has $O(2^{\omega(d)})$ roots modulo $d$. For the quadratic expressions the constant term one rules out primes of the leading coefficient, and the allowed primes are odd. For $qU+V$, if $U$ is the varying variable then $q\nmid V$, so any contributing $d$ is coprime to $q$. The case $c_0qm+1$ is linear in $m$.

Each residue contributes $O(H/d)$ integers since $d\le Y^{1/4}$. Using (2) and the divisor moment estimate gives a bound $O_j(H(\log(2Y))^{C_j})$ for any fixed moment on the longer interval. Sum over the shorter interval and the $O(\log^2(2Y))$ pairs of intervals. Each box has area $O(Y)$. This bounds the sum of the individual $j$th powers by $O_j(Y(\log(2Y))^{C'_j})$.

Finally the number of factorizations at a fixed $m$ is $O(\tau(m))$. Raising the sum to the $k$th power costs a factor $O_k(\tau(m)^{k-1})$ in front of the sum of $k$th powers. Cauchy-Schwarz over the pairs removes this weight using the moment of order $2k$ just obtained and $\sum_{m\le2Y}\tau(m)^{2k-1}\ll_k Y(\log(2Y))^{O_k(1)}$. This proves (1). $\square$

## 5. Why large auxiliary moduli cannot cover

We give the covering argument explicitly. It adapts the distortion method of [Balister, Bollobas, Morris, Sahasrabudhe and Tiba](https://arxiv.org/pdf/2211.01417#page=3). For earlier versions with repeated moduli see [Klein, Koukoulopoulos and Lemieux](https://arxiv.org/pdf/2212.01299#page=3) and [Duan, Ge, Wang, Wang and Xue, Theorem 1.4 and Lemma 5.1](https://arxiv.org/pdf/2611.03290#page=12). The latter paper already develops the requisite second-moment method in the uniform group setting. We need uniformity as the multiplicities vary with $q,b$ and allow a product measure supported on local squares.

**Lemma 5.** Suppose a finite product space has independent coordinates indexed by primes, with arbitrary base measures. A forbidden event of modulus $m$ is the intersection over $p^e\parallel m$ of restrictions on the $p$-coordinate, each of probability at most $C/p^e$. Suppose at most $A(m)$ events have modulus $m$, with
$$
 \sum_{Y\le m<2Y}A(m)^4\le B Y(\log(2Y))^D\qquad(Y\ge1).
$$
There is an $H_0$ depending only on $B,C,D$ such that the events with $m\ge H_0$ cannot cover. In fact if $s$ coordinates are used, the base probability of avoiding them all is at least $2^{-s-1}$.

**Proof.** Take a cutoff $H\ge2$ and use only events with $m\ge H$. Reveal the coordinates in increasing order. At stage $p$ consider the events whose largest prime divisor is $p$. Given the past, let $\alpha$ be the base probability that the new coordinate completes any such event. If $\alpha\le1/2$, sample the base law conditioned on avoiding the forbidden set. Otherwise retain the base law. This choice is always defined, preserves the past, and increases any conditional probability by at most a factor two. The probability of a stage failure is at most $2\mathbb E\alpha^2$, where expectation is over the altered past.

Put $K=\max(2,2C)$. By successive conditioning any past restriction of modulus $d$ has probability at most $K^{\omega(d)}/d$. The intersection of two past restrictions satisfies this bound with the least common multiple of their moduli. At each shared coordinate the intersection has at most the smaller individual probability.

Square the union bound for $\alpha$. If $m=p^e a$ and $n=p^f b'$ have largest prime $p$ with $p\nmid ab'$, their fresh-coordinate probabilities multiply to at most $C^2 p^{-e-f}$. The past costs at most $K^{\omega([a,b'])}/[a,b']$, where brackets denote lcm. Since $e+f\ge1+\max(e,f)$,
$$
 \mathbb E\alpha^2\ll_C \frac1p
 \sum_{\substack{P^+(m)=P^+(n)=p\\m,n\ge H}}
 \frac{A(m)A(n)K^{\omega([m,n])}}{[m,n]} .                            \tag{3}
$$
Here $P^+(m)$ is the largest prime factor. We have multiplied the terms of a conditional union bound. The two fresh-coordinate events need no independence.

Use $2A(m)A(n)\le A(m)^2+A(n)^2$ and symmetry. For fixed $m$ put $t=n/\gcd(m,n)$. Then $[m,n]=mt$ and there are at most $\tau(m)$ choices of $n$ per $t$. The sum of $K^{\omega(t)}/t$ over integers with prime factors at most $p$ is
$$
 \prod_{\ell\le p}\left(1+\frac K{\ell-1}\right)\ll_K(\log(2p))^K.
$$
Consequently (3) is bounded by a constant times
$$
 \frac{(\log(2p))^K}{p}
 \sum_{\substack{P^+(m)=p\\m\ge H}}
 \frac{A(m)^2 K^{\omega(m)}\tau(m)}m .                                \tag{4}
$$

For clarity we check that the tail tends to zero uniformly over the possible envelopes $A$. Take $\theta=1/(4\log(2p))$. Cauchy-Schwarz bounds the sum in (4) by
$$
 \left(\sum_{m\ge1}\frac{A(m)^4}{m^{1+\theta}}\right)^{1/2}
 \left(\sum_{\substack{P^+(m)=p\\m\ge H}}
 \frac{K^{2\omega(m)}\tau(m)^2}{m^{1-\theta}}\right)^{1/2}.
$$
The first factor is at most a fixed power of $\log(2p)$ times a constant by summing the dyadic hypothesis. In the second sum replace $m^{-1+\theta}$ by $H^{-\theta}m^{-1+2\theta}$. The Euler factor at $p$ has no constant term since $p\mid m$. It is $O_K(1/p)$ because $p^{2\theta}\le e^{1/2}$ and $2\theta<1/2$. The other factors are $1+O_K(1/\ell)$ for $\ell<p$, using $\ell^{2\theta}\le e^{1/2}$. Their product is at most a fixed power of $\log(2p)$.

The total altered probability of any failure is therefore at most
$$
 C_1\sum_p p^{-3/2}(\log(2p))^{C_2}
       \exp\left(-\frac{\log H}{8\log(2p)}\right).                    \tag{5}
$$
The series with the exponential removed converges. Dominated convergence lets us make (5) less than $1/2$ with $H$ absolute for the given constants. The final distribution has density at most $2^s$ relative to the base product. This proves the claimed base probability and the lemma. $\square$

### Application to the formulas

Use the largest needed prime power at each coordinate. At $p=2,3,q$ choose uniform lifts of the fixed residues modulo $8,3,q$ respectively. At any other $p$ choose uniformly among square units. If $p^e\parallel m=M/\gcd(M,24q)$, prescribing one compatible residue modulo the $p$-part of $M$ costs $p^{-e}$ at the fixed primes and $2/\varphi(p^e)\le3/p^e$ at every other prime. These are precisely the restrictions of Lemma 5.

**Theorem 6.** Every finite covering list gives at least one compatible test in the allowed types with $q\mid M$ and $M\le C_0q$, where $C_0$ is an absolute constant.

Indeed Lemma 3 discards every test with $q\nmid M$. If all remaining tests had $m\ge H_0$, Lemmas 4 and 5 would provide an uncovered choice of residues. The Chinese remainder theorem and Dirichlet's theorem would give infinitely many missed primes. Thus $M\le24qH_0$ for some test. The small test need only meet the class. It need not cover it alone.

In fact when all small tests are absent we can require the missed primes to be soluble. Choose a fresh prime $\ell\equiv3\bmod4$ outside the finite set of moduli and impose $n\equiv-4\bmod\ell$. Test II2 with $Q=\ell$ and $D=1$ then supplies a solution. The extra progression is coprime to the existing modulus.

## 6. Counting the covered classes

By Theorem 6 the only moduli we need to count have $M=tq$ with bounded $t$. In I2, I3 and II3 the number of choices of parameters and roots is bounded absolutely. In I1 the surviving rows have $u=qd$ with bounded $d$, so there are at most $\tau(4dq+1)$ choices per $d$. In I4 and II1 there are at most $\tau(Aq+B)$ choices for each bounded pair $A,B$. In II2 there are at most
$$
 \tau\left(((tq+1)/4)^2\right)\le\tau_3(tq+1)
$$
choices for each bounded $t$ with $tq\equiv3\bmod4$. Here $\tau_3$ counts ordered three-factor decompositions. The inequality follows from $2j+1\le(j+1)(j+2)/2$ at each prime power.

For fixed positive $A,B$, the Brun-Titchmarsh inequality gives
$$
 \sum_{X<q\le2X}\tau(Aq+B)\ll_{A,B}X,\qquad
 \sum_{X<q\le2X}\tau_3(Aq+B)\ll_{A,B}X\log X.                         \tag{6}
$$
First cancel $\gcd(A,B)$ by submultiplicativity. For two factors take the smaller divisor $d\ll\sqrt X$. For three take the product of the two smallest factors $d\ll X^{2/3}$ with $O(\tau(d))$ possibilities for the factors and their positions. The congruence $Aq+B\equiv0\bmod d$ determines at most one class, which must be a unit class since $q>d$ for large $X$. The bound is $O_{A,B}(X/(\varphi(d)\log X))$ primes per class. The Euler products through $X$ give
$$
 \sum_{d\le X}1/\varphi(d)\ll\log X,\qquad
 \sum_{d\le X}\tau(d)/\varphi(d)\ll(\log X)^2 .
$$
These prove (6) and, by dyadic summation, the upper bounds of Theorem 1. For the analytic inputs used here and below see [Elsholtz and Tao, Appendix A, (A.10) and (A.14)](https://arxiv.org/pdf/1107.1010#page=50).

### Why the harmonic estimate allows larger individual counts

The introduction of [Dahan's companion paper, p. 3](https://arxiv.org/pdf/2611.08717#page=3) discusses a pointwise ceiling of $\tau_3(q+1)+\tau_3(3q+1)$ for single-prime witnesses. [Proposition 4.34 and its scope discussion](https://arxiv.org/pdf/2608.24035v2#page=37) in the earlier paper concern a specific two-parameter count. It is important to distinguish that count from coverage as defined in Section 1. Under the latter definition even $\rho_I(q)$ can exceed the displayed ceiling.

Take the prime $q=10938427$. We have
$$
 q+1=4\cdot2734607,\qquad 3q+1=2\cdot16407641,\qquad
 2q+1=3\cdot5\cdot7\cdot11\cdot13\cdot31\cdot47.
$$
The two large cofactors are prime, so the first two numbers have $\tau_3$ values $18$ and $9$. Exactly $32$ divisors $e$ of $2q+1$ satisfy $e\equiv7\bmod8$. Indeed, for each subset of the five prime factors other than $3,5$, precisely one of the choices $1,3,5,15$ gives this residue. These divisors are distinct modulo $q$. Every proper divisor is less than $q$, and $2q+1\equiv1\bmod q$ could collide only with $1$, which is excluded.

For each such $e$ take $b=-e^{-1}\bmod q$. On our prime class $8q\mid en+1$. Put $C=(2q+1)/e$ and $Z=(en+1)/4$. Row I4 gives the three positive integer denominators
$$
 CZ,\qquad \frac{CZ}{2q},\qquad nZ.
$$
Their reciprocals sum to $(e+1/n)/Z=4/n$. Only the third denominator is divisible by $n$ for sufficiently large primes. This proves $\rho_I(q)\ge32>27$. The example concerns the pointwise extension to our definition. It leaves the harmonic estimate and the bound for the restricted parameter system intact.

### Matching lower bound for Type I

For $X<q\le2X$ take each $f\le X^{1/4}$ with $f\equiv3\bmod4$ and $f\mid4q+1$. The class $b=-f\bmod q$ has a single I1 formula with $u=q$. Explicitly put
$$
 x=(n+f)/4,\qquad y=(nx+x^2/q)/f,\qquad z=(nq+x)/f.
$$
Since $q\mid x$ and $f\mid4q+1$, all three values are positive integers. The identity
$$
 4/n=1/x+1/y+1/(nz)
$$
follows from $4xy-n(x+y)=x^2/q$ and $xy=(x^2/q)z$. The constant terms of $x,y$ are nonzero, so the type is correct at all sufficiently large primes.

Different $f$ give distinct residues at a fixed $q$. Count primes $q\equiv-4^{-1}\bmod f$ by Bombieri-Vinogradov. The main term on this dyadic interval is
$$
 \gg \frac X{\log X}
 \sum_{\substack{f\le X^{1/4}\\ f\equiv3\bmod4}}\frac1{\varphi(f)}
 \gg X.
$$
The summed errors are $O_A(X/(\log X)^A)$ for any fixed $A$. This gives a positive constant per dyadic interval after weighting by $1/q$.

### Matching lower bound for Type II

For $q\equiv3\bmod4$ put $B=(q+1)/4$. Each divisor $D\mid B^2$ yields the II2 class $b=-4D\bmod q$ with the formula
$$
 x=(Bn+D)/q,\qquad z=(B+(B^2/D)n)/q,\qquad
 4/n=1/x+1/(nB)+1/(nz).
$$
Indeed $4B=q+1$ gives the two integrality conditions and $(qx-Bn)(qz-B)=B^2n$ gives the identity. The first denominator has nonzero constant term. Divisors $D\le B$ give distinct nonzero classes, so at least $\tau(B^2)/2$ classes occur.

This count is directly related to [Dahan's untruncated count](https://arxiv.org/pdf/2608.24035v2#page=36). Writing $D/B=u/a$ in lowest terms gives a bijection between $D\mid B^2$ and coprime pairs $(u,a)$ with $ua\mid B$. Indeed $B=ac$, $D=uc$ and $uc\mid a^2c^2$ is equivalent to $u\mid c$. Then $-4D\equiv-ua^{-1}\bmod q$. The formal count $\tau(B^2)$ can include collisions. For example $q=31$, $B=8$, $D=1,32$ give the same residue. The restriction $D\le B$ retains at least half of the count without a collision.

Use $\tau(B^2)=\sum_{d\mid B}2^{\omega(d)}$ and restrict to $d\le X^{1/4}$. Counting $q\equiv-1\bmod4d$ gives the main term
$$
 \gg\frac X{\log X}\sum_{d\le X^{1/4}}\frac{2^{\omega(d)}}{\varphi(4d)}
 \gg X\log X.
$$
For the last inequality use $\varphi(4d)\le4d$ and count ordered coprime factorizations of $d$. The harmonic weight of coprime pairs $a,b'\le X^{1/8}$ is $\gg(\log X)^2$, since pairs sharing a prime cost at most the fraction $\sum_\ell1/\ell^2<1$ of the unrestricted weight.

For the error, let $E_d$ be the absolute progression error in the interval for this class modulo $4d$. Then
$$
 \left(\sum_{d\le X^{1/4}}2^{\omega(d)}E_d\right)^2
 \le\left(\sum_d E_d\right)\left(\sum_d4^{\omega(d)}E_d\right),
$$
with both sums on the right in the same range. Bombieri-Vinogradov bounds the first by $O_A(X/(\log X)^A)$ for arbitrary $A$. The second is $O(X(\log X)^4)$ by the trivial bound $E_d\ll X/\varphi(d)$ and an Euler product. Thus the errors are negligible. Each dyadic interval contributes $\gg\log X$ to the prime harmonic sum. This finishes Theorem 1. $\square$

## 7. Verification and scope

The [Lean file](PolynomialCovers.lean) and [goal body](PolynomialCovers.tactics) check the divisibility calculation and the implication $q\le t^5$ for three large divisors, and the finite probability reweighting step with pointwise cost at most two and forbidden mass at most $2\alpha^2$. They use Lean 4.19. The full distortion estimate, the seven-family argument, the use of distribution results for primes and the two asymptotic conclusions are written proofs.

The [independent arithmetic checks](polynomial_cover_check.py) test the explicit lower-bound constructions at primes $3<q\le1000$. They verify 288 Type I examples and 798 Type II examples, and check the small-modulus bound in 2,368 divisor classes. They also check all 32 classes in the pointwise example and compute the comparison value 27. These finite checks do not establish asymptotic estimates.

The seven shapes, the use of square classes and the second-moment distortion method have published or preprint antecedents cited above. The proposed contributions are the uniform count of tests at fixed auxiliary modulus and the resulting bound for arbitrary finite lists on one prime class. The result does not settle the Erdos-Straus conjecture. A solution on every prime could still require a choice among infinitely many formulas.
