# math-slop

A collection of solutions to math problems I got curious about. Each write-up starts with the question and walks through the proof. When a solution relies on a computation, there’s code alongside it so you can check it yourself.

The first two are about sorting numbers around a circle. You can swap any pair, and the sorted order can start anywhere. How many swaps could you need if someone picked the worst possible arrangement? For 22 numbers the answer is 19, and for 24 it’s 21. [Read the circular-sorting proofs](circular-sorting/README.md).

Another question is about polynomial multiplication. Can you multiply a given four-term polynomial by an integer polynomial and get a product where every coefficient is +1 or −1? This write-up gives explicit answers for four degree-15 cases and checks how small each product can be. [Read the proof and run the checker](algebra/littlewood-quadrinomials/README.md).

How large can a critical group or a Fano simplex be? How many prime residue classes can a finite list of Egyptian fraction formulas cover? [Four research drafts on unit fractions](unit-fractions/README.md) explore these questions, with Lean proofs of selected steps and Python checks of the examples.
