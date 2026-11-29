"""Check the 26-label circular sorting witness and the published comparison."""

witness = [
    0, 6, 4, 18, 5, 25, 12, 9, 16, 2, 19, 3, 15,
    13, 11, 23, 7, 24, 10, 17, 14, 1, 21, 8, 22, 20,
]
published = [
    0, 19, 16, 7, 11, 18, 3, 6, 1, 21, 20, 13, 10,
    12, 15, 5, 4, 25, 9, 22, 24, 8, 23, 2, 14, 17,
]


def cycle_lengths(labels, shift):
    seen = set()
    lengths = []
    for start in range(26):
        if start in seen:
            continue
        x = start
        length = 0
        while x not in seen:
            seen.add(x)
            length += 1
            x = (labels[x] + shift) % 26
        lengths.append(length)
    return sorted(lengths)


expected = {
    0: [1, 1, 24], 1: [1, 25], 2: [1, 1, 24],
    4: [26], 5: [1, 25], 13: [2, 24],
}
assert sorted(witness) == sorted(published) == list(range(26))
assert all(witness[17*x % 26] == 17*witness[x] % 26 for x in range(26))
profiles = [cycle_lengths(witness, k) for k in range(26)]
covered = set()
for start, lengths in expected.items():
    k = start
    while k not in covered:
        assert profiles[k] == lengths
        covered.add(k)
        k = 17*k % 26
    assert k == start
assert covered == set(range(26))
print("Witness cycle counts:", *(len(row) for row in profiles))
for name, labels, minimum in [("Witness", witness, 23), ("Published", published, 22)]:
    swaps = min(26 - len(cycle_lengths(labels, k)) for k in range(26))
    assert swaps == minimum
    print(f"{name} minimum: {swaps} swaps")
