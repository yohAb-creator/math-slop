# The circular sorting number on 24 labels is 21

Place the labels $0,1,\ldots,n-1$ on a circle. A move swaps any two labels. An arrangement is sorted if, reading clockwise from 0, one sees the labels in increasing order. Let $t(n)$ denote the maximum, over all arrangements, of the minimum number of moves needed to sort them.

**Theorem.** $t(24)=21$.

## What was known

Bastide, Bishnoi, Groenland, Gijswijt and Joshi proved $t(n)\le n-3$ when $n\ge4$ is divisible by 2 or 3. Table 1 of their June 2026 revision reports $20\le t(24)\le21$, and their supplementary table gives an arrangement requiring 20 swaps. In Section 7 they specifically ask for the value of $t(24)$ because $t(23)=21$ and a decrease at 24 was still possible. Their formula $t(3p)=3p-3$ applies to prime $p$; here $24=3\cdot8$. [Theorem 3 and Corollary 5](https://arxiv.org/pdf/2510.18529v3#page=3) · [Table 1](https://arxiv.org/pdf/2510.18529v3#page=19) · [Section 7](https://arxiv.org/html/2510.18529v3#S7) · [Supplementary table, row 24](https://arxiv.org/src/2510.18529v3/anc/tn_bound_summary.txt)

## Proof

Number the positions clockwise from 0 to 23, and write $\pi(x)$ for the label at position $x$. Work modulo 24. Each sorted target has the form $x\mapsto x-k$. Adding $k$ to every label turns this target into the identity and preserves every swap of positions. Let $c_k$ be the number of cycles of $x\mapsto\pi(x)+k$, including fixed points.

Sorting to target $k$ takes exactly $24-c_k$ swaps. Each swap can increase the cycle count by at most one, and sorting ends with 24 fixed points. Conversely, a cycle of length $m$ can be split into fixed points in $m-1$ swaps. Summing over the cycles gives the stated distance.

**Upper bound.** The displacements $x-\pi(x)$ sum to zero because $\pi$ permutes the labels. If they were all distinct, their sum would be $0+1+\cdots+23=276\equiv12\pmod{24}$. Thus some displacement $k$ occurs at least twice. The corresponding positions are fixed points of $x\mapsto\pi(x)+k$, and the remaining positions contain at least one more cycle. Hence $c_k\ge3$ for some $k$, so every arrangement sorts in at most 21 swaps.

**Lower bound.** Put these labels clockwise, in the order shown:

```text
12 7 5 20 18 9 14 22 3 8 23 13 0 11 1 16 21 2 10 15 6 4 19 17
```

For the twelve even values of $k$, the shifted permutation has exactly three cycles. For the twelve odd values it has exactly two. The code below checks every shift. The minimum over all sorted targets is therefore $24-\max_k c_k=24-3=21$, proving the theorem. In particular, $t(24)=t(23)$. ∎

## Verification

This standalone Python 3 script follows each cycle once. It also checks the authors' published example using the same convention.

```python
witness = [
    12, 7, 5, 20, 18, 9, 14, 22, 3, 8, 23, 13,
    0, 11, 1, 16, 21, 2, 10, 15, 6, 4, 19, 17,
]
published = [
    0, 1, 14, 20, 2, 16, 9, 8, 17, 15, 12, 21,
    6, 7, 4, 11, 19, 5, 23, 18, 10, 13, 3, 22,
]


def cycle_counts(labels):
    assert sorted(labels) == list(range(24))
    counts = []
    for k in range(24):
        seen = set()
        cycles = 0
        for start in range(24):
            if start in seen:
                continue
            cycles += 1
            x = start
            while x not in seen:
                seen.add(x)
                x = (labels[x] + k) % 24
        counts.append(cycles)
    return counts


counts = cycle_counts(witness)
print("Cycle counts in shift order:", *counts)
assert counts == [3, 2] * 12
assert 24 - max(counts) == 21
assert 24 - max(cycle_counts(published)) == 20
```
