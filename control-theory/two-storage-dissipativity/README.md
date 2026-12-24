# When do two storage functions imply strict dissipativity?

Mario Zanon asks whether two-storage strict dissipativity and strict dissipativity are equivalent under the standing assumptions of [*Rethinking Strict Dissipativity for Economic MPC*](https://arxiv.org/abs/2603.08535), [Remark 3.17, p. 14](https://arxiv.org/pdf/2603.08535#page=14). All numbering below refers to arXiv:2603.08535v2, 26 November 2026, unless another paper is named.

**The answer is no in general and yes when the feasible state–input set is compact.** The counterexample has one state variable, polynomial data and a compact state interval. It can stay at $x=1$ for arbitrarily little cost, but every such step costs something. This distinction lets the optimal state trajectories remain unique.

The compact-case proof gives a slightly stronger result. Compactness of the state set suffices if the set of transitions achievable within a given cost bound is closed jointly in the endpoints and the bound.

## The two conditions

Consider a discrete-time system with state $x\in\mathbb R^{n_x}$, input $u\in\mathbb R^{n_u}$, successor $y=f(x,u)$ and stage cost $\ell(x,u)$. Write

$$
H=\{(x,u):h(x,u)\le 0\},\qquad
X=\{x:\text{some }u\text{ satisfies }(x,u)\in H\}.
$$

Thus $X$ is Zanon's $X_h$. We work with compact $X$ throughout. A feasible step has $(x,u)\in H$ and $y\in X$. The origin with zero input is a feasible equilibrium of cost zero.

A **storage** is a bounded function $\lambda:X\to\mathbb R$, continuous at zero with $\lambda(0)=0$, for which every feasible step satisfies

$$
L_\lambda(x,u)=\ell(x,u)+\lambda(x)-\lambda(y)\ge 0.
$$

A continuous function on $\mathbb R$ is positive definite if it vanishes at zero and is positive everywhere else. In [Definition 2.8, p. 5](https://arxiv.org/pdf/2603.08535#page=5) the two conditions are as follows.

- **Strict dissipativity.** Some storage satisfies $L_\lambda(x,u)\ge\rho(\|x\|)$ on every feasible step for some positive definite $\rho$.
- **Two-storage strict dissipativity.** Two storages satisfy $\lambda_1(x)-\lambda_2(x)\ge\gamma(\|x\|)$ on $X$ for some positive definite $\gamma$.

The forward implication is [Zanon's Theorem 3.10](https://arxiv.org/pdf/2603.08535#page=12). Given a strict storage, take $\lambda_1=\lambda$ and $\lambda_2(x)=\lambda(x)-\rho(\|x\|)$. The second function is bounded since $X$ is compact, has the required behavior at zero and satisfies

$$
L_{\lambda_2}(x,u)
=L_\lambda(x,u)-\rho(\|x\|)+\rho(\|y\|)
\ge \rho(\|y\|).
$$

The gap is exactly $\rho(\|x\|)$. The question concerns the converse.

## A polynomial counterexample

Let $x\in[-1,1]$ and $u=(v,w,t)\in[-1,1]\times\mathbb R^2$. Set

$$
\begin{aligned}
f(x,u)&=v, & h(x,u)&=(x^2-1,v^2-1),\\
\ell(x,u)&=x^2+v^2-2x^2v^2+R, & R&=(xv-wt)^2+t^2.
\end{aligned}
$$

The two identities that control the example are

$$
\begin{aligned}
\ell-(x^2-v^2)&=2v^2(1-x^2)+R\ge0,\\
\ell-(v^2-x^2)&=2x^2(1-v^2)+R\ge0.
\end{aligned}
$$

The first inequality is an equality precisely when $v=t=0$. Indeed, $R=0$ forces $t=0$ and $xv=0$. If $v\ne0$, then $x=0$ and the first right side is $2v^2>0$. Interchanging $x$ and $v$ shows that equality in the second holds precisely when $x=t=0$.

**Two storages exist.** Take $\lambda_1(x)=x^2$ and $\lambda_2(x)=-x^2$. The identities give both storage inequalities. The functions are bounded and continuous on $X$, vanish at zero and have gap $2|x|^2$.

**No strict storage exists.** At $x=v=1$ the storage terms cancel for every choice of $\lambda$. For any $\varepsilon>0$ take $w=1/\varepsilon$ and $t=\varepsilon$. Then

$$
L_\lambda(1,u)=\ell(1,u)=(1-wt)^2+t^2=\varepsilon^2.
$$

Strict dissipativity would give $\rho(1)\le\varepsilon^2$ for every $\varepsilon>0$, contradicting $\rho(1)>0$. The infimum zero is never attained, since $t=0$ and $wt=1$ are incompatible.

## Why the counterexample meets the standing assumptions

The data are polynomial, hence twice continuously differentiable and bounded on bounded sets of states and inputs. At the origin $f(0,0)=\ell(0,0)=0$ and $h(0,0)\le0$. The identities give $\ell\ge |x^2-v^2|$, so all feasible average costs are nonnegative. The zero equilibrium attains average cost zero, as required by [Definition 2.1](https://arxiv.org/pdf/2603.08535#page=2).

### Forward and backward optima

For $x_0=a$, [problem (3)](https://arxiv.org/pdf/2603.08535#page=2) and [problem (4)](https://arxiv.org/pdf/2603.08535#page=3) use the following signed values, with $\ell_k=\ell(x_k,u_k)$.

$$
\begin{aligned}
V_+(a)&=\inf\liminf_{N\to\infty}\sum_{k=0}^{N-1}\ell_k
&&\text{over feasible futures with }x_N\to0,\\
V_-(a)&=\sup\limsup_{N\to\infty}\sum_{k=-N}^{-1}(-\ell_k)
&&\text{over feasible pasts with }x_{-N}\to0.
\end{aligned}
$$

On each step let $d_k=\ell_k-x_k^2+x_{k+1}^2$ and $e_k=\ell_k+x_k^2-x_{k+1}^2$. Both are nonnegative. Telescoping gives

$$
\begin{aligned}
\sum_{k=0}^{N-1}\ell_k &= a^2-x_N^2+\sum_{k=0}^{N-1}d_k,\\
\sum_{k=-N}^{-1}(-\ell_k)&=-a^2+x_{-N}^2-\sum_{k=-N}^{-1}e_k.
\end{aligned}
$$

Going directly from $a$ to zero and staying there attains the forward lower bound $a^2$. Staying at zero until the last step from zero to $a$ attains the backward upper bound $-a^2$. Both paths use $w=t=0$. Any positive residual at a fixed step persists in every longer sum. The equality cases therefore force **every forward successor and every backward predecessor to be zero** on the respective optimal paths.

This verifies attainment and uniqueness of the state trajectories. [Assumption 2.3, p. 4](https://arxiv.org/pdf/2603.08535#page=4) allows nonunique inputs. Its other requirements hold as well.

- Both value domains equal the closed interval $X$, so the local domain inclusion holds globally. The functions $V_+$ and $-V_-$ both equal $a^2$ on $X$. They are continuous there and lower semicontinuous when extended by $+\infty$ off $X$.
- For every radius, $X$ itself bounds both families of optimal states. The compact singleton $\{(0,0,0)\}$ supplies a feasible input for every state. Assumption 2.3(ii) requires such a selection. The paper gives compactness of all of $H$ as a sufficient condition.

The backward equations constrain the predecessor and input jointly, as in [Lemma 2.10](https://arxiv.org/pdf/2603.08535#page=6). One can also make the dynamics invertible at fixed input by replacing $v$ everywhere with $x+b$ and using $(b,w,t)$ as the input. This gives the same feasible state trajectories and costs.

### Relaxed optima

In [problems (6) and (7)](https://arxiv.org/pdf/2603.08535#page=3) the successor is $y=f(x,u)+z$ for an unrestricted slack $z$, and the stage cost becomes $\ell+p$ with the same sign conventions. Denote the values by $V_\oplus,V_\ominus$. Choose $p(x,u,z)=3|z|$. Both $v$ and $y=v+z$ lie in $[-1,1]$ by feasibility, including the final backward endpoint by (7c). Thus

$$
|y^2-v^2|\le2|z|,\qquad
\ell+3|z|\ge |x^2-y^2|+|z|.
$$

Each relaxed residual in the telescoping argument is at least $|z|$. The original paths with zero slack attain the same bounds, so every optimal slack vanishes. The optimal state trajectories remain unique and

$$
V_\oplus(a)=V_+(a)=a^2,\qquad V_\ominus(a)=V_-(a)=-a^2.
$$

The same domain and continuity conclusions hold. The penalty is bounded on bounded sets, vanishes for $z=0$ and is positive otherwise. Whenever $x_j\to0$ and $f(x_j,u_j)\to0$, one has $p(x_j,u_j,-f(x_j,u_j))=3|f(x_j,u_j)|\to0$. This verifies [Assumption 2.6, p. 5](https://arxiv.org/pdf/2603.08535#page=5).

All four infinite-horizon optima are therefore attained. The missing minimum concerns the separate problem of going from $1$ to $1$ in exactly one step.

## Equivalence in the compact case

**Theorem.** Under Zanon's standing assumptions, the two conditions are equivalent on $X$ if $H$ is compact. More generally, it suffices that $X$ be compact and that the following set be closed in $X\times X\times\mathbb R$.

$$
E=\{(x,y,c):\text{some }u\text{ has }(x,u)\in H,\ f(x,u)=y,\ \ell(x,u)\le c\}.
$$

If $H$ is compact, its projection $X$ is compact. For any convergent sequence in $E$, choose a witnessing input for each triple. Compactness of $H$ gives a convergent subsequence of state–input pairs. Continuity of $f,\ell$ makes the limiting input a witness for the limiting triple. The counterexample fails this closedness test since $(1,1,\varepsilon^2)\in E$ for every $\varepsilon>0$ but $(1,1,0)\notin E$.

To specify the hypotheses precisely, the proof uses only the zero-cost equilibrium, continuity of $f,\ell$ for the compact-$H$ reduction, and the following properties of the forward problems from [Assumption 2.6](https://arxiv.org/pdf/2603.08535#page=5).

- The relaxed forward problem uses $y=f(x,u)+z$ with arbitrary $z\in\mathbb R^{n_x}$, the same constraint $(x,u)\in H$, and cost $\ell+p$ for a finite nonnegative penalty satisfying $p(x,u,0)=0$. The state must still converge to zero.
- Its value $W=V_\oplus$ is lower semicontinuous on $X$ and agrees with $V_+$ at zero when $V_+(0)$ is finite. At every state with finite $W$, the optimum is attained and the optimal state trajectory is unique.

**Proof.** It remains to construct a strict storage from two separated storages. First we show that a path staying away from the origin must incur a definite cost in a bounded number of steps. Then we count visits away from the origin and spread this cost over individual steps.

### 1. Two bounds on a step

Write $m=(\lambda_1+\lambda_2)/2$, $g=(\lambda_1-\lambda_2)/2$ and $L=\ell+m(x)-m(y)$. Applying the two storage inequalities to $m+g$ and $m-g$ gives

$$
L\ge |g(x)-g(y)|,\qquad g(x)\ge \tfrac12\gamma(\|x\|).
$$

Both $m$ and $g$ are bounded, continuous at zero and zero there.

We first check that $W$ is finite. Telescoping a storage inequality along a path from zero converging to zero gives a nonnegative lower limit for its cost by continuity of the storage at zero. The zero path attains zero, so $V_+(0)=W(0)=0$ by exactness. From any $x\in X$ one can choose a feasible $u$ and use $z=-f(x,u)$ to jump to zero at finite cost. Conversely, from zero one can jump to $x$ with $u=0$ and $z=x$. If $W(x)=-\infty$, this would force $W(0)=-\infty$.

Thus Assumption 2.6 gives a finite lower semicontinuous $W$ and, from each state, an attained relaxed optimum with a unique state trajectory converging to zero. Prepending a feasible step with $z=0$ to an optimum from $y$ gives

$$
W(x)\le\ell(x,u)+W(y).
$$

In particular, a finite path on which every step gives equality can be extended to a relaxed optimum by following an optimizer at its endpoint.

### 2. Paths that stay away from zero

Fix $r>0$. We claim there is an integer $K\ge1$ such that any path of $K$ steps with all $K+1$ states of norm at least $r$ satisfies $\sum_{i=0}^{K-1} L_i\ge1$, where $L_i=L(x_i,u_i)$.

Suppose instead that there are arbitrarily long such paths of total rotated cost less than 1. Record the accumulated original cost along each path by $b_0=0$, $b_{i+1}=b_i+\ell_i$. Since $L_i\ge0$, every prefix satisfies

$$
0\le b_i+m(x_0)-m(x_i)<1,\qquad
|b_i|\le B=1+2\sup_{x\in X}|m(x)|.
$$

Center these paths at their midpoints. For each fixed window of indices $-j,\ldots,j$, the pairs $(x_i,b_i)$ lie in the compact set

$$
D=\{x\in X:\|x\|\ge r\}\times[-B,B].
$$

Extract convergent subsequences on successively larger windows and take the diagonal subsequence. Closedness of $E$ gives a path indexed by all integers with

$$
(x_i,b_i)\in D,\qquad (x_i,x_{i+1},b_{i+1}-b_i)\in E
\quad\text{for every }i\in\mathbb Z.
$$

Let $\mathcal P$ be the set of all paths satisfying these two relations. It is nonempty, compact by the same diagonal argument, and invariant under shifts in both directions. Along each such path, choose a witnessing input on each step. Then

$$
b_{i+1}-b_i\ge\ell(x_i,u_i)\ge W(x_i)-W(x_{i+1}),
$$

so $F_i=b_i+W(x_i)$ is nondecreasing in $i$.

The lower semicontinuous function $F_0$ attains a minimum $q$ on $\mathcal P$. By shift invariance, $F_i\ge q$ on every path for every index. On a minimizing path we therefore have $F_i=q$ for all $i\le0$. Recenter that path at $-j$ and take a convergent subsequence as $j\to\infty$. For each fixed $i$, the recentered paths eventually have $F_i=q$. The set $\{F_i\le q\}$ is closed, so the limit has $F_i=q$ at every index.

Both step inequalities above must now be equalities. Every finite forward prefix of this limiting path extends to a relaxed optimum from $x_0$ by Step 1. Uniqueness forces all these prefixes to agree with the same optimal state trajectory. That trajectory converges to zero, contradicting $\|x_i\|\ge r$. This proves the claim.

### 3. Counting visits

Let $M=\max_{x\in X}\|x\|$. If $M=0$, any storage is already strict since the required lower bound vanishes on $X$. Otherwise fix $0<\epsilon\le M$ and put

$$
\delta=\tfrac12\min_{\epsilon\le s\le M}\gamma(s)>0.
$$

Choose $0<r<\epsilon$ so that $g(x)<\delta/2$ when $\|x\|<r$, and take $K$ from Step 2. On an arbitrary path of $n$ steps let $N_\epsilon$ count indices $0\le k<n$ with $\|x_k\|\ge\epsilon$.

For each such $k$, examine the states from index $\max(0,k-K)$ through $k$. We have $g(x_k)\ge\delta$.

- If some state in the window has norm less than $r$, the variation bound in Step 1 gives a total $L$ of at least $\delta/2$ between it and $x_k$.
- Otherwise, if $k\ge K$, Step 2 gives total $L$ at least 1 in the window.
- If $k<K$, the bound $g(x_0)+\sum_{i=0}^{k-1}L_i\ge g(x_k)$ always suffices, even at $k=0$.

Each $L_i$ can appear only in windows ending at $i+1,\ldots,i+K$, and the initial term $g(x_0)$ is used at most $K$ times. Summing gives

$$
N_\epsilon\le C_\epsilon\left(g(x_0)+\sum_{i=0}^{n-1} L_i\right),
\qquad C_\epsilon=\frac{K}{\min(1,\delta/2)}.
$$

### 4. Constructing the strict storage

Take $\epsilon_j=2^{-j}M$ for $j\ge1$. Define

$$
\begin{aligned}
\phi_j(s)&=\min\{1,\max\{0,|s|/\epsilon_j-1\}\},\\
\rho(s)&=\sum_{j=1}^{\infty}\frac{2^{-j}}{1+C_{\epsilon_j}}\,\phi_j(s).
\end{aligned}
$$

The series converges uniformly since each summand is bounded by $2^{-j}$. It vanishes at zero and is positive at every $s\ne0$ because $\phi_j(s)=1$ for all sufficiently large $j$. Thus $\rho$ is continuous and positive definite.

Since $\phi_j$ vanishes on $[-\epsilon_j,\epsilon_j]$ and never exceeds 1, the sum of $\phi_j(\|x_i\|)$ over the path is at most $N_{\epsilon_j}$. Multiplying the visit bounds by the series weights and summing gives

$$
\sum_{i=0}^{n-1}\rho(\|x_i\|)
\le g(x_0)+\sum_{i=0}^{n-1}L_i.
$$

Let $A(x)$ be the supremum over all finite feasible paths from $x$, including the empty path, of

$$
\sum_{i=0}^{n-1}\bigl(\rho(\|x_i\|)-L_i\bigr).
$$

The empty path and the preceding bound give $0\le A(x)\le g(x)$. In particular $A$ is bounded, vanishes at zero and is continuous there. Prepending a feasible step $x\to y$ to paths from $y$ gives $A(x)\ge\rho(\|x\|)-L(x,u)+A(y)$. Hence

$$
\ell(x,u)+(m+A)(x)-(m+A)(y)\ge \rho(\|x\|).
$$

This proves that $m+A$ is a strict storage and completes the equivalence. $\square$

## What was already known

**The implication and the linear-quadratic case.** The proof from strict dissipativity to two storages at the start of this note is [Zanon, Theorem 3.10](https://arxiv.org/pdf/2603.08535#page=12). In [*Economic Linear Quadratic MPC With Non-Unique Optimal Solutions*, Assumptions 4.6–4.7 and Theorem 4.8](https://arxiv.org/pdf/2511.15630#page=7), Zanon proves the equivalence of the two matrix conditions for controllable linear-quadratic systems. The counterexample here has a quartic cost. [Remark 3.7, pp. 11–12](https://arxiv.org/pdf/2603.08535#page=11) and [Remark 3.17](https://arxiv.org/pdf/2603.08535#page=14) of the nonlinear paper identify the remaining question under the standing assumptions.

**An earlier separation of the definitions.** [Angeli and Grüne (2024), *Dissipativity in Infinite Horizon Optimal Control and Dynamic Programming*, §7.2.1, equations (7.5)–(7.6)](https://link.springer.com/article/10.1007/s00245-024-10103-y) give the system $y=-x+u$, with $x,y\in[-2,2]$, cost $\ell=\eta x+|u|$ and Bellman solutions $\psi_\alpha(x)=\alpha|x|+\eta x/2$. Here $0<\eta<1$ and $0\le\alpha<1-\eta$.

Their example already separates the two definitions if one drops the standing assumptions. To see this, take $\alpha>0$ and use $-\psi_0$ and $-\psi_\alpha$ as the storages. Their gap is $\alpha|x|$. Since $|y|-|x|\ge-|u|$,

$$
\ell-\psi_\alpha(x)+\psi_\alpha(y)
=|u|+\eta u/2+\alpha(|y|-|x|)
\ge (1-\eta/2-\alpha)|u|.
$$

The same calculation works with $\alpha=0$. Yet $u=0$ gives the cycle $x\to -x\to x$ of total cost zero, which contradicts any strict bound at $x\ne0$.

There are two obstacles to using this example for Remark 3.17. The cost is nonsmooth. Also, from any nonzero $x$ a direct step to zero has finite cost, and the storage inequality bounds the forward value below. If a forward optimum is attained, prepending the free cycle gives another optimum. The two state paths must differ, since equality would force a periodic path converging to zero from $x\ne0$. Thus attainment and uniqueness in Assumption 2.3 cannot both hold.

**The polynomial on the stationary step.** [Laurent, *Sums of Squares, Moment Matrices and Optimization over Polynomials*, 2008 manuscript, p. 238](https://homepages.cwi.nl/~monique/files/laurent-ima.pdf#page=82) gives exactly $t^2+(tw-1)^2$ and the sequence $(t,w)=(\varepsilon,1/\varepsilon)$ as an example of an unattained infimum. This is the cost above when $x=v=1$.

**Turnpikes and travel costs.** [Grüne and Müller, *On the relation between strict dissipativity and turnpike properties*, Theorem 4.1](https://www.ist.uni-stuttgart.de/de/institut/team/PDFs_MA-Seiten/MM/Muller_Grune_SCL16.pdf#page=10) characterize strict dissipativity with bounded storage by dissipativity with bounded storage together with a bound on time spent away from equilibrium for paths whose cost exceeds the steady-state benchmark by at most a fixed amount. The counterexample violates such a bound. Taking $v=1$, $t=1/N$ and $w=N$ keeps the state at $1$ for $N$ steps at total cost $1/N$. The compact-case proof derives its own visit bound and retains the term $g(x_0)$ to ensure continuity of the constructed storage at zero.

[Houska and Müller, *Cost-to-travel functions*, §2](https://faculty.sist.shanghaitech.edu.cn/faculty/boris/paper/CostToTravelFunctions.pdf#page=2) assume compact inputs and obtain a minimum for every feasible fixed-duration, fixed-endpoint problem. The transition from $1$ to $1$ in one step shows exactly where that framework excludes the example here.

**Earlier failures of ordinary dissipativity.** [Grüne and Müller, Examples 4.3–4.4](https://www.ist.uni-stuttgart.de/de/institut/team/PDFs_MA-Seiten/MM/Muller_Grune_SCL16.pdf#page=13) and the two 2013 examples discussed by [Müller, Angeli and Allgöwer, §III, reference 17](https://flore.unifi.it/retrieve/e398c381-3af2-179a-e053-3705fe0a4cff/ecoMPC_TAC12_2column_rev3.pdf#page=4) fail ordinary dissipativity. Such examples cannot supply the pair of storages required here.

**Priority.** The separation without the standing assumptions and the polynomial nonattainment mechanism both have precedents. We are unaware of an earlier counterexample satisfying all the hypotheses of Remark 3.17 or an earlier proof of the compact-case converse in the form given here. We make no claim of priority for either result.
