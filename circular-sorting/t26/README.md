# The circular sorting number on 26 labels is 23

Arrange the labels $0,1,\ldots,25$ on a circle. A move swaps any two labels. A target is sorted if, reading clockwise from 0, the labels increase in order. Let $t(26)$ be the largest number of swaps an arrangement requires when the best sorted target is chosen.

**Theorem.** $t(26)=23$.

## What was known

Adin, Alon and Roichman proved $t(2p^k)\ge 2p^k-2k-2$ for odd primes $p$ and integers $k\ge1$. Setting $p=13$ and $k=1$ gives $t(26)\ge22$. Bastide, Bishnoi, Groenland, Gijswijt and Joshi proved $t(n)\le n-3$ for even $n\ge4$. Their June 2026 revision lists $22\le t(26)\le23$, and their supplementary table supplies an arrangement requiring 22 swaps. Their Propositions 38 and 40 also bound both orders of their wreath-product construction at 22 swaps for $26=2\cdot13$. [Adin et al., Proposition 3.7](https://arxiv.org/pdf/2502.14398v2#page=11) · [Bastide et al., Theorem 3](https://arxiv.org/pdf/2510.18529v3#page=3) · [Table 1](https://arxiv.org/pdf/2510.18529v3#page=19) · [Supplementary table, row 26](https://arxiv.org/src/2510.18529v3/anc/tn_bound_summary.txt) · [Appendix B](https://arxiv.org/html/2510.18529v3#A2)

## Proof

Number the positions clockwise from 0 to 25 and let $\pi(x)$ be the label at position $x$. Work modulo 26. For a shift $k$, write $f_k(x)=\pi(x)+k$ and let $c_k$ count its cycles, including fixed points. Adding $k$ to every label turns the sorted target $x\mapsto x-k$ into the identity and preserves every swap. Reaching that target takes exactly $26-c_k$ swaps. Indeed, one swap can increase the cycle count by at most one, and each cycle of length $m$ can be split into fixed points in $m-1$ swaps. The best target therefore takes $26-\max_k c_k$ swaps.

**Upper bound.** The 26 displacements $x-\pi(x)$ sum to zero modulo 26. If all were distinct, their sum would be $0+1+\cdots+25=325\equiv13\pmod{26}$. Choose two distinct positions with the same displacement $k$. Both are fixed points of $f_k$, and the remaining positions contain at least one more cycle. Thus $c_k\ge3$ and every arrangement sorts in at most 23 swaps.

**Lower bound.** Take the following clockwise arrangement:

```text
0 6 4 18 5 25 12 9 16 2 19 3 15 13 11 23 7 24 10 17 14 1 21 8 22 20
```

For this permutation, $\pi(17x)=17\pi(x)$ modulo 26, as can be checked from the list. Multiplication by 17 is invertible and sends the cycles of $f_k$ to those of $f_{17k}$, since $17f_k(x)=f_{17k}(17x)$. It suffices to trace cycles for the first shift in each row:

| Shift | All shifts in its orbit | Cycle lengths |
| ---: | --- | --- |
| 0 | 0 | 1, 1, 24 |
| 1 | 1, 17, 3, 25, 9, 23 | 1, 25 |
| 2 | 2, 8, 6, 24, 18, 20 | 1, 1, 24 |
| 4 | 4, 16, 12, 22, 10, 14 | 26 |
| 5 | 5, 7, 15, 21, 19, 11 | 1, 25 |
| 13 | 13 | 2, 24 |

These six rows cover every rotation. The largest cycle count is three, so even the best target takes $26-3=23$ swaps. ∎

The [Python checker](verify.py) checks every shift directly and also verifies the published 22-swap arrangement. Run `python verify.py` from this folder. The [Lean proof](Proof.lean) verifies both bounds in the cycle-count formulation with Lean 4.19.0.
