# Circular sorting by arbitrary swaps

Place distinct labels on a circle and allow a swap between any two positions. The circular sorting number $t(n)$ is the largest number of swaps an arrangement requires when every clockwise rotation of the sorted order is allowed.

| Result | Proof and prior bounds | Python checker | Lean proof |
| --- | --- | --- | --- |
| $t(22)=19$ | [22 labels](t22/README.md) | [verify.py](t22/verify.py) | [Proof.lean](t22/Proof.lean) |
| $t(24)=21$ | [24 labels](t24/README.md) | [verify.py](t24/verify.py) | [Proof.lean](t24/Proof.lean) |
| $t(26)=23$ | [26 labels](t26/README.md) | [verify.py](t26/verify.py) | [Proof.lean](t26/Proof.lean) |

Each proof gives an explicit arrangement and checks every target rotation. The Python checkers also verify the corresponding examples from the published supplementary table.

From any result folder, run `python verify.py` with Python 3. To verify both bounds in the cycle-count formulation, run `lean Proof.lean` with Lean 4.19.0. The Lean proofs use only the bundled Lean libraries.

Each folder also includes `Proof.tactics` for rerunning the SchemaTeach harness against `Proof.lean`. The harness goals are `CircularSorting22.Exact19`, `CircularSorting24.Exact21`, and `CircularSorting26.Exact23`, respectively.
