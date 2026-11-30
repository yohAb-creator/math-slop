# A degree-49 counterexample over $\mathbb F_7$

Gutierrez and Jiménez Urroz conjectured that their recursively defined local permutation polynomial $f_n$ has reduced total degree $n(q-2)$ for odd prime powers $q>3$. **For $q=7$ and $n=10$, its degree is $49$.** The conjectured degree is $50$. [Original paper, equation (3) and Conjecture 1](https://doi.org/10.1007/s13370-025-01247-3)

## Proof

Work over $\mathbb F_7$. Let $t$ exchange $0$ and $1$ and fix every other element. The published recurrence specializes to

$$
f_1=x_1,\qquad f_i=t\bigl(f_{i-1}^{\,5}+x_i^5\bigr).
$$

We use the unique polynomial representative of each function with every variable's exponent at most six, obtained by reducing modulo $x_i^7-x_i$ in each variable.

For a univariate function $h$, its reduced polynomial is $\sum_{b\in\mathbb F_7}h(b)(1-(X-b)^6)$ because $1-(X-b)^6$ is $1$ at $b$ and $0$ at the other six points. Reading off two coefficients and using $6=-1$ in the field gives

$$
[X^6]h=-\sum_b h(b),\qquad [X^5]h=-\sum_b b\,h(b).
$$

Fix all but one input of $f_{10}$. The resulting function is a permutation because it is a composition of fifth powering, translations, and $t$, and $\gcd(5,6)=1$. Its values therefore sum to zero. By the first identity, the coefficient of the sixth power in that variable vanishes for every choice of the other inputs. Uniqueness of the reduced representative makes this coefficient the zero polynomial. Thus every exponent is at most five, and $x_1^5\cdots x_{10}^5$ is the only possible monomial of degree $50$.

To find its coefficient, start with $B_0(a)=a$ and compute nine seven-entry tables by

$$
B_{j+1}(a)=-\sum_{b\in\mathbb F_7} b\,B_j\bigl(t(a^5+b^5)\bigr).
$$

Indeed, extracting $[x_i^5]$ from $B_j(f_i)$ gives $B_{j+1}(f_{i-1})$ by the second identity. Extracting in order from $x_{10}$ down to $x_2$ leaves $B_9(x_1)$. The nine iterations give

$$
\bigl(B_9(0),\ldots,B_9(6)\bigr)=(6,6,2,0,1,1,5).
$$

The polynomial $6+4X^3+3X^4$ takes precisely these seven values, so it is the reduced representative of $B_9$. Its missing $X^5$ term rules out degree $50$, while its $3X^4$ term gives $x_1^4x_2^5\cdots x_{10}^5$ coefficient $3$. Hence $\deg f_{10}=49$.

## Verification and prior work

The [Lean proof](Proof.lean) defines the recurrence over `ZMod 7` and identifies its unique reduced representative in mathlib's `MvPolynomial (Fin 10) (ZMod 7)`. The statement `SevenCounterexample.ExactDegree` specifies its total degree and the coefficients of the two monomials used above. The table entries are intermediate certificates. Lean checks the initial row, all nine transitions, and the coefficient extraction identity that connects them to the polynomial.

To replay the kernel check from this folder with Lean and Lake installed, run

~~~sh
lake update
lake env lean Proof.lean
~~~

SchemaTeach returned `verified` on Lean 4.19.0. The [verification record](verification.json) contains the source hashes and the three axioms reported by the kernel, `propext`, `Classical.choice`, and `Quot.sound`. To run the same theorem through SchemaTeach, use the following arguments with the harness launcher from this folder.

~~~text
check --project . --lake lake --lean lean --spec Proof.lean --goal SevenCounterexample.ExactDegree --tactics Verify.tactics --timeout 360
~~~

Run the [verification script](verify.py) from this folder with Python 3.8 or later. It computes the nine tables and interpolates the last one, using only the standard library.

~~~sh
python verify.py
~~~

The authors give the univariate interpolation test in Lemma 1 of their companion paper and restate the nested recurrence in §4. Their Corollary 2 treats the single composition $t(\sum_i x_i^{q-2})$. We are unaware of an earlier report of the $q=7$, $n=10$ counterexample for the nested recurrence. [Gutierrez and Jiménez Urroz, *Local Permutation Polynomials of Maximum Degree Over Prime Finite Fields*](https://doi.org/10.1007/s40840-025-01825-5)
