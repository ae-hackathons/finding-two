# Finding two good items

**Formal proof in Lean 4**

[Slides 9–11](talk.pdf#page=9) explain the proof and show the Lean code for the main steps. The appendix speaker notes contain the full source. The [Lean project](lean-proof.zip) includes the source files, build instructions and verification log. The same ZIP is attached to the PDF.

[Run the demo](https://ae-hackathons.github.io/finding-two/) · [Speaker notes](TALK.md) · [Slides](talk.pptx) · [Lean and test output](checks.txt)

Each truthful test asks whether a chosen group contains at least one good item. Adapt the next test to previous answers. Name any two good items, or report the count if there are fewer than two. The number of good items is unrestricted.

## What we proved

For n = 2^k − 1 items and k ≥ 3, the exact minimum is 2k questions. Seven items need six, 15 need eight and 31 need ten. This answers an infinite family in the truthful adaptive version of [Gupta and Katona, Problem 3, p. 6](https://link.springer.com/content/pdf/10.1007/s42519-026-00560-9.pdf#page=6). We do not claim a general formula for all n or all target counts.

## Why the count-only rule matters

[Two.lean](Two.lean) allows a leaf to report just zero or one. Even so, different singletons must reach different leaves. If they followed the same path, their union would follow it too, making a report of one false. Thus there are at least F(n) = 1 + n + n(n−1)/2 distinguishable cases. These include every empty, singleton and pair world.

Five items give 16 cases. Four questions would require a first split of 8 and 8. A no leaves an unrestricted smaller universe of m items, with F(m) cases. F(3) = 7 and F(4) = 11, so that split is impossible. Seven items give 29 cases. With five questions, no can retain at most four items by the previous result. That leaves at least 18 cases for yes and only 16 endings.

## How the proof scales

Suppose 2N−1 items could be solved in 2k+1 tests where N = 2^k and k ≥ 3. The first yes branch and the no-then-yes branch together can hold at most 3N²/2 cases. Two consecutive no answers must therefore leave at least F(2N−1) − 3N²/2 cases. This exceeds F(N−2) by N/2 − 1. At least N−1 items remain with only 2k−1 questions, contradicting the previous size. The Lean theorem lower proves this induction, including the base case.

For the upper bound, binary search with an extra empty candidate finds one item or establishes emptiness. Remove a found item and repeat. The theorem first handles the continuation after each search. The theorem exactFamily combines both bounds.

## Originality and scope

The lower bound uses classical group-testing ideas and the upper bound uses ordinary binary search. The lower-bound reasoning is closely related to identification with at most two defectives, where a promise excludes larger sets. See [Chang, Hwang and colleagues on two defectives](https://www.sciencedirect.com/science/article/pii/0166218X82900671). We have not verified priority. This is a weaker originality candidate than the one-lie project. The tests demonstrate a mathematical search guarantee, with no empirical claims about AI oversight.

## Reproduce

Open index.html locally or use the live demo. With Node.js, Lean 4.19.0 and Lake installed, run the following in the repository.

```sh
node test.js
lake update
lake exe cache get
lake build
```

The JavaScript tests enumerate the demo inputs. The Lean proof covers arbitrary adaptive strategies in the stated family. The checked declarations use only propext, Classical.choice and Quot.sound. See checks.txt for the local compiler output using a cached mathlib v4.19.0.

## General calculation

The [exact finite solver](METHOD.md) handles arbitrary input sizes, target counts and lie budgets. Lean proves its correctness and minimality. It is exponential and practical only on small inputs. The demo and family proofs above are independent of this solver.

## All target counts with fixed tests and truthful answers

[Fixed.lean](Fixed.lean) proves exactly n nonadaptive tests are necessary and sufficient for every positive target g. Test each item individually for the upper bound. For the lower bound, consider any nonempty set of good items. If the solver names g items, deleting a named item must change an answer. If the solver reports a count, deleting any good item must change an answer. Every deletion in this sequence therefore loses at least one yes and can never gain one. There are n deletions starting from the full universe. This is a direct extension of a standard deletion argument, with limited novelty. See [the Lean log](fixed-checks.txt).
