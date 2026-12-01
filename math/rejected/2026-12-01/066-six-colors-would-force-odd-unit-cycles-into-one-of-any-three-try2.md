# Six colors would force odd unit cycles into one of any three parts of the plane

- Hypothesis: #66 The plane needs seven colors ([file](../../hypotheses/066-the-plane-needs-seven-colors.md), [Lean](../../formal/H066.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [066-six-colors-would-force-odd-unit-cycles-into-one-of-any-three-try2.lean](066-six-colors-would-force-odd-unit-cycles-into-one-of-any-three-try2.lean)

## Result
Split the plane into three parts in any way. Assuming the hypothesis, one of the parts contains a closed polygon (a "unit cycle") with an odd number of sides, where each side has length exactly 1 and every vertex lies in that part. Vertices may repeat, so this is a closed walk of odd length. In graph terms, the unit-distance graph of at least one part is not bipartite.

## How it follows from the hypothesis
1. Fix a 3-coloring `c` and a color `k`. A unit path in class `k` of length `n` is a sequence of points of color `k` in which each step has length 1. Such paths can be started trivially (`upath_refl`), extended by one unit step (`upath_step`), joined end to end with their lengths adding (`upath_append`), and reversed (`upath_reverse`).
2. Suppose the result fails. Then for each `k`, every closed unit path in class `k` has even length (`no_odd_closed`).
3. Two unit paths from the same start `r` to points `x` and `y` that are at distance 1 and both in class `k` can be joined into a closed path of length `n + 1 + m`. That length is even, so `n` and `m` have opposite parities (`parity`).
4. Pick a base point for each point's component using Hilbert's epsilon (`upRep`). Points joined by a unit step in the same class get the same base point (`upRep_eq`), and every point can be reached from its base point (`upRep_spec`).
5. Give each point a bit: 0 if some even-length path reaches it from its base point, 1 otherwise (`upCol`). By step 3, two points of the same class at distance 1 get different bits (`upCol_adj`).
6. Combining the class (3 values) with the bit (2 values) gives a 6-coloring of the plane. By the hypothesis, two points at distance 1 get the same 6-color. They then share both the class and the bit, which contradicts step 5.

## Why the hypothesis is needed
Without the hypothesis, the claim would be false as soon as the plane has a proper 6-coloring. Merging the six colors in pairs then splits the plane into three parts, and each part's unit-distance graph has an obvious proper 2-coloring, so no part contains an odd unit cycle. So the result can only be proved by settling whether the plane can be 6-colored, which is open. Even the recent claim that five colors are not enough would only give the version with two parts (2 × 2 = 4 colors), not three.

The step from the hypothesis is real work. It turns a statement about colorings of the whole plane into a finite object inside one part: an explicit odd cycle. That takes an infinite bipartiteness argument: choosing a base point for each component by choice, and the parity bookkeeping for joining and reversing paths.

```lean
/-- In every partition of the plane into three classes, some class contains a closed
walk of odd length whose steps all have length exactly 1. -/
def Result : Prop :=
  ∀ c : Plane → Fin 3, ∃ k : Fin 3, ∃ n : ℕ, Odd n ∧ ∃ p : ℕ → Plane,
    p n = p 0 ∧ ∀ i < n, c (p i) = k ∧ dist (p i) (p (i + 1)) = 1
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The Lean `Result` says what the English claims: for every 3-coloring, some class has an odd closed unit walk. Walks are allowed. n = 1 can't happen, since p 1 = p 0 would need a distance of 1 from a point to itself. So the result only says that some class's unit-distance graph is not bipartite. The English doesn't claim more than that.

The problem is FROM_WILD. Result is just the hypothesis restated. The equivalence is standard: a graph has χ ≤ 2k exactly when its vertices split into k parts that each induce a bipartite subgraph. You can pair up 2k color classes, or 2-color each bipartite part. With k = 3, "no 3-partition into bipartite parts" is the same statement as "χ(plane) ≥ 7". The writeup even admits this in its own "Why the hypothesis is needed" section: if Result fails, you get a 6-coloring, and if there is a 6-coloring, Result fails. So Result ⟺ Hypothesis (using choice).

The epsilon base points and parity bookkeeping are just the routine proof that a graph with no odd cycles can be 2-colored. That step is general graph theory and has nothing to do with the plane. The "wild" content goes in and comes back out unchanged. This is a reformulation, not a consequence. It's not worth keeping.

On novelty: I ran one search for the general partition equivalence. It found no single source stating it outright. But both directions are textbook arguments (a 2-colorable graph is bipartite, and pairing up color classes). One hit is close: Bucić & Sudakov state a cover version, where G has χ ≤ k for even k exactly when it can be covered by k/2 bipartite sets. I didn't search for the plane-specific wording. I'm calling it KNOWN because the argument is folklore, not because I found it written down for the plane.

Sources:
- [Bucić & Sudakov, "Isolating highly connected induced subgraphs" (arXiv:1406.1671)](https://arxiv.org/pdf/1406.1671)
- [Diestel, Graph Theory, Ch. 5 (Colouring)](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch5.pdf)
- [Hadwiger–Nelson problem (Wikipedia)](https://en.wikipedia.org/wiki/Hadwiger%E2%80%93Nelson_problem)
