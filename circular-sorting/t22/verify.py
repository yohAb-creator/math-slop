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
