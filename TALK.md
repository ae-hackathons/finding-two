## Finding two good items

Seven items need six questions

A truthful test tells us whether a group contains a good item. We must name two good items or report how many there are if fewer than two exist.

Counting suggests five questions might work. We proved that six is the exact minimum.

We allow any number of good items. We only require a count for zero or one.

https://github.com/ae-hackathons/finding-two

## The paper asks what happens beyond one

“The answer is not known even in the case when no lie is allowed.”

Problem 3 asks for several good items. We study two, with truthful answers and a chance to change the next test after each reply.

We solved every size one below a power of two, starting at seven. Larger target counts remain outside this result.

Gupta and Katona leave the choice of search model broad. This talk specifies the adaptive version.

https://link.springer.com/content/pdf/10.1007/s42519-026-00560-9.pdf#page=6

## Try the two searches

Select 3 and 6

Run the first three tests. Once the search finds 6, it removes that item and searches again.

Switch off 3 and reset the search by changing the selection.

Try the empty set as well. The extra candidate 0 represents no good item in the remaining group.

https://ae-hackathons.github.io/finding-two/

## Why do we need 29 distinct endings?

1 empty set + 7 singletons + 21 pairs

Each pair needs its own output. Even if we report only a count, two different singletons cannot share a path.

If both singletons give the same answers, their union gives them too. Reporting one would be wrong for the pair.

Any question hits the union exactly when it hits at least one singleton. This remains true at every step of an adaptive path.

https://github.com/ae-hackathons/finding-two/blob/main/Two.lean

## Four questions cannot handle five items

16 cases require an 8–8 split

After a no, the untested items remain possible. Three remaining items give 7 cases. Four give 11.

No group leaves exactly 8 cases after no. One branch must exceed the 8 available endings.

The counts include the empty case and every set of size one or two. A five-item game has exactly 16 such cases.

https://github.com/ae-hackathons/finding-two/blob/main/Two.lean

## Five questions cannot handle seven items

At most 11 cases can go to no

After no, four questions remain. At most four items can remain possible, giving at most 11 cases.

That forces at least 18 of the 29 cases into yes. Only 16 endings fit.

A larger remaining set would contain a five-item subproblem. The upper bound uses two ordinary binary searches.

https://github.com/ae-hackathons/finding-two/blob/main/Two.lean

## The same obstruction repeats

7, 15 and 31 items need 6, 8 and 10 tests

Assume 15 items fit in seven tests. The first yes branch fits 64 cases and the no-then-yes branch fits 32.

Of 121 cases, at least 25 reach two no answers. Six items give only 22 cases, so at least seven items would have to fit in five tests.

Lean repeats this step algebraically. For 2 to the power k minus 1 items and k at least 3, the exact answer is 2k.

https://github.com/ae-hackathons/finding-two/blob/main/Two.lean

## What we verified

All 128 hidden sets passed

Lean checked exactFamily using only propext, Classical.choice and Quot.sound. It proves both the lower bound and the strategy.

The seven-item demo used at most six tests. The formal result covers infinitely many sizes.

We have not established publication priority. The lower bound also relates to classical group testing with at most two defectives.

https://github.com/ae-hackathons/finding-two/blob/main/checks.txt

## Formal proof in Lean 4

[Slides 9–11](talk.pdf#page=9) explain the proof and show the Lean code for the main steps. The appendix speaker notes contain the full source. The [Lean project](lean-proof.zip) includes the source files, build instructions and verification log. The same ZIP is attached to the PDF.

### 9. Why two items require distinct endings

Each pair forces its own output. Two different singletons cannot share a path, since their union would follow it too and make a count of one wrong. Five items give 16 cases, but no first test can split them eight and eight.

The no branch leaves a smaller unrestricted universe. Three remaining items give seven cases and four give eleven. Seven items therefore leave at least eighteen yes cases for sixteen endings at depth five.

### 10. The obstruction repeats at larger sizes

Let N = 2ʲ with j ≥ 3. For 2N − 1 items, a tree of depth 2j + 1 can allocate at most 3N²/2 endings to yes and no-then-yes together. Two no replies must leave at least N − 1 items with just 2j − 1 tests.

Subtracting the cases for N − 2 items from that remaining count gives N/2 − 1, which is positive. Induction rules out this depth. The construction below starts two successive binary searches.

### 11. Two binary searches meet the bound

Allow one extra candidate for an empty set and halve the candidates at each question. After finding one item, remove it and search all remaining items. The lower bound rules out one fewer test.

Lean uses j = k + 3. A leaf may name two good items or report the count zero or one. Every reply must be truthful.
