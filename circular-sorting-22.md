# The circular sorting number on 22 labels is 19

Arrange the labels $0,1,\ldots,n-1$ on a circle. A move swaps any two labels. The arrangement is sorted if, reading clockwise from label 0, one sees $0,1,\ldots,n-1$ in order. Let $t(n)$ be the maximum, over all arrangements, of the minimum number of moves needed to sort them.

**Theorem.** $t(22)=19$.

## What was known

Adin, Alon and Roichman proved $t(2p^k)\ge 2p^k-2k-2$ for every odd prime $p$ and integer $k\ge1$. Taking $p=11$ and $k=1$ gives $t(22)\ge18$. [Adin et al., Proposition 3.7, p. 11](https://arxiv.org/pdf/2502.14398v2#page=11)

Bastide, Bishnoi, Groenland, Gijswijt and Joshi proved $t(n)\le n-3$ whenever $n\ge4$ is divisible by 2 or 3. In November 2025, Bishnoi identified 22 as the smallest open case. Table 1 of their June 2026 revision still records $18\le t(22)\le19$, and the supplementary table gives a 22-label arrangement requiring 18 swaps. The question left by those bounds was whether any arrangement requires 19. [Bishnoi’s open-problem statement](https://anuragbishnoi.wordpress.com/2025/11/04/circular-sorting/) · [Bastide et al., Theorem 3, p. 3](https://arxiv.org/pdf/2510.18529v3#page=3) · [Table 1, p. 19](https://arxiv.org/pdf/2510.18529v3#page=19) · [Supplementary table, row 22](https://arxiv.org/src/2510.18529v3/anc/tn_bound_summary.txt)

## Proof

Number the positions clockwise from 0 to 21 and let $\pi(x)$ be the label at position $x$. Work modulo 22. Each sorted target has the form $x\mapsto x-k$ for one $k$. Adding $k$ to every label turns that target into the identity and preserves every swap of positions. It therefore suffices to sort $f_k(x)=\pi(x)+k$ to the identity.

If $f_k$ has $c_k$ cycles, counting fixed points, this takes exactly $22-c_k$ swaps. A swap either joins two cycles or splits one, so reaching 22 fixed points takes at least $22-c_k$ swaps. Conversely, a cycle of length $m$ can be sorted in $m-1$ swaps by placing one label at a time in its final position. Summing over the cycles gives the matching upper bound. The best rotation therefore takes $22-\max_k c_k$ swaps.

**Upper bound.** Since $\pi$ permutes the labels, the 22 displacements $x-\pi(x)$ sum to zero modulo 22. If they were all distinct, their sum would be $0+1+\cdots+21=231\equiv11\pmod{22}$. Choose two distinct positions with the same displacement $k$. Both are fixed points of $f_k$, since $\pi(x)+k=x$ at each. The remaining 20 positions contain at least one more cycle. Hence $c_k\ge3$, so every arrangement can be sorted in at most 19 swaps.

**Lower bound.** Take the following labels in clockwise order:

```text
3 20 6 10 11 15 4 1 21 14 18 16 7 5 9 2 0 19 8 12 13 17
```

For $k=0,1,\ldots,21$, the cycle counts $c_k$, in order, are

```text
2 3 2 3 2 3 2 3 2 3 2 1 2 3 2 3 2 3 2 3 2 3
```

Their maximum is three. Even the best rotation of this arrangement requires $22-3=19$ swaps. Together the two bounds give $t(22)=19$. ∎

## Verification

This standalone Python 3 script follows each cycle until it returns to a visited position. It checks all 22 rotations of the witness and repeats the calculation for the published example.

```python
witness = [
    3, 20, 6, 10, 11, 15, 4, 1, 21, 14, 18,
    16, 7, 5, 9, 2, 0, 19, 8, 12, 13, 17,
]
published = [
    0, 17, 1, 9, 13, 18, 14, 19, 8, 4, 11,
    6, 3, 5, 21, 20, 15, 16, 7, 10, 12, 2,
]


def cycle_counts(labels):
    assert sorted(labels) == list(range(22))
    counts = []
    for k in range(22):
        seen = set()
        cycles = 0
        for x in range(22):
            if x in seen:
                continue
            cycles += 1
            while x not in seen:
                seen.add(x)
                x = (labels[x] + k) % 22
        counts.append(cycles)
    return counts


counts = cycle_counts(witness)
print("Witness cycle counts:", *counts)
assert counts == [2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 1,
                  2, 3, 2, 3, 2, 3, 2, 3, 2, 3]
assert 22 - max(counts) == 19
assert 22 - max(cycle_counts(published)) == 18
```
