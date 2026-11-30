"""Check the integer products and independently compute the minimum degrees."""

import re
from pathlib import Path


def first_allowed_length(a, b):
    # Bit j encodes the coefficient of x^j over F_2.
    divisor = (1 << 15) | (1 << b) | (1 << a) | 1
    remainder = 0
    for length in range(1, (1 << 15) + 1):
        # S_length = x*S_(length-1) + 1. The input remainder has degree < 15.
        remainder = (remainder << 1) ^ 1
        if remainder & (1 << 15):
            remainder ^= divisor
        if remainder == 0:
            return length
    raise ValueError("No return to zero in the degree-15 remainder space")


def check_product(a, b, length, masks):
    plus = masks["pos", a, b]
    minus = masks["neg", a, b]
    assert plus & minus == 0
    size = max(plus.bit_length(), minus.bit_length())
    assert size + 15 == length
    # Multiply explicitly over Z, independently of the bit-parallel Lean proof.
    product = [0] * length
    for i in range(size):
        q = ((plus >> i) & 1) - ((minus >> i) & 1)
        for exponent in (0, a, b, 15):
            product[i + exponent] += q
    assert all(c in (-1, 1) for c in product)


def main():
    source = Path(__file__).with_name("Proof.lean").read_text(encoding="utf-8")
    entries = re.findall(r"^def (pos|neg)_(\d+)_(\d+) : Nat := 0x([0-9a-f]+)$",
                         source, flags=re.MULTILINE)
    masks = {(side, int(a), int(b)): int(hex_digits, 16)
             for side, a, b, hex_digits in entries}
    for a, b, length in [(10, 14, 10922), (10, 12, 32766),
                         (4, 12, 31682), (6, 8, 32766)]:
        assert first_allowed_length(a, b) == length
        check_product(a, b, length, masks)
        print(f"1 + x^{a} + x^{b} + x^15: minimum degree {length - 1}")


if __name__ == "__main__":
    main()
