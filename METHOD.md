# An exact finite calculation for arbitrary sizes

[Solver.lean](Solver.lean) computes the minimax cost for a finite set U, target g and at most t adversarial lies. Use g = 1 and t = 1 for Problem 2. For the truthful adaptive version of Problem 3 use any positive g and t = 0. The count-only rule permits a report of r if every possible world contains exactly r < g good items.

This is a finite recurrence. It does not simplify the answer to a closed formula. A naïve search over decision trees is already finite. The useful part here is how to represent all possible worlds and check a stopping condition without enumerating those worlds.

## State and transition

One record stores a set T of items still allowed, groups H that must be hit, and the number of lies remaining. It represents every subset of T intersecting every group in H. Initially T = U, H is empty and the remaining budget is t.

For a question Q and a received answer, keep one successor per record assuming the answer was honest. A yes appends Q to H. A no removes Q from T. If the record still has budget, also keep the opposite successor with one less lie remaining. The union of the records is the exact set of possibilities. The theorem step_ok verifies this transition.

## Why a large family needs only a few checks

A record is feasible exactly when T itself hits every required group. Ignore infeasible records. Item i is mandatory in a feasible record precisely when it belongs to T and deleting it from T breaks a required group. Every smaller set avoiding i would also miss that group. This is the lemma must.

We can name g items if at least g items are mandatory in every feasible record. We can report r < g if every feasible record has top size r and all its items are mandatory. Indeed, if a deletion works, there are at least two possible counts in that record. The theorem finish_ok covers both output rules, including inconsistent transcripts.

## Exact minimax recurrence

At depth zero use the stopping test. At depth d+1 try every subset Q of U and accept if both updated states succeed at depth d for some Q. A strategy that finishes early can repeat an empty question and ignore the extra answers. Theorem check_ok proves the equivalence to an arbitrary adaptive tree. The theorem finite proves the upper limit n(2t+1) via repeated singleton tests. The theorem exactCost proves that optimum returns a feasible depth and that every feasible depth is at least that large.

At depth d the direct implementation keeps at most one record per possible set of lie positions. For one lie this gives at most d+1 records, for truthful answers only one. Trying all pools at each node still costs exponential time. This is a reference implementation for tiny inputs. Use the separate family theorems for large examples.

## Reproduce the comparison

After lake build, run the following with Python 3.11 or later.

```sh
python3 crosscheck.py lake env lean
```

Tiny.lean evaluates the proved function. The Python comparator independently enumerates individual hidden sets and remaining lie counts. The checks cover n = 0 through 4 without lies and n = 0 through 2 with one lie, with g ranging from 0 to n+1. See [solver-checks.txt](solver-checks.txt). The tests do not establish mathematical priority. Decision-tree recursion and consistency checks are standard methods.
