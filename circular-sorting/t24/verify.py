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
