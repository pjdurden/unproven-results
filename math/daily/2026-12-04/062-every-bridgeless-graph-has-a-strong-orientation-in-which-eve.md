# Every bridgeless graph has a strong orientation in which every cut of 6 or more edges is crossed at least twice in each direction

- Hypothesis: #62 Tutte 5-flow conjecture ([file](../../hypotheses/062-tutte-5-flow-conjecture.md), [Lean](../../formal/H062.lean))
- Date: 2026-12-04
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); proof attempts without the hypothesis failed (evidence, not proof); not reviewed by a human; Lean rebuild passed at 9pm but the referee DISPUTES its meaning, origin or novelty
- Lean: [062-every-bridgeless-graph-has-a-strong-orientation-in-which-eve.lean](062-every-bridgeless-graph-has-a-strong-orientation-in-which-eve.lean)

## Result
Let G be any finite bridgeless graph. Then G has an orientation with these properties:
* every edge cut (the set of edges between a vertex set S and its complement) that contains at least one edge is crossed at least once in each direction, so the orientation is strongly connected on each component;
* every edge cut with at least 6 edges is crossed at least twice in each direction.

Unconditionally, Robbins' theorem gives the first property. Seymour's 6-flow theorem, together with the counting below, gives two crossings in each direction only for cuts of at least 7 edges. A cut of 6 edges split 5 to 1 is compatible with every known flow theorem. The hypothesis rules out exactly this split.

## How it follows from the hypothesis
1. Apply the hypothesis to G. This gives an antisymmetric integer function f that vanishes off the edges and is conserved at every vertex. On every edge, f is nonzero with |f| < 5. So |f(v,w)| ≤ 4 for all pairs, and f(v,w) ≠ 0 on edges (`main`).
2. Orient v → w exactly when f(v,w) > 0. Only edges get an orientation, and antisymmetry with f ≠ 0 on edges gives each edge exactly one direction.
3. Antisymmetry gives Σ_{v∈S} Σ_{w∈S} f(v,w) = 0. Conservation then gives Σ_{v∈S} Σ_{w∉S} f(v,w) = 0, so the net flow across every cut is zero (`cross_sum_zero`, `pair_sum_zero`).
4. Split this zero sum into its positive and negative parts. Each forward arc carries at least 1, and each backward arc carries at most 4. This gives #out(S) ≤ 4·#in(S). Applying the same argument to -f gives #in(S) ≤ 4·#out(S) (`count_bound`).
5. Edges correspond to pairs with f ≠ 0. Splitting by sign gives |δ(S)| = #out + #in (`core`).
6. Arithmetic. If |δ(S)| ≥ 1 and one side were 0, the other side would be at most 0. If |δ(S)| ≥ 6 and one side were at most 1, the total would be at most 1 + 4 = 5.

## Why the hypothesis is needed
The conclusion fails exactly when some cut of size 6 to 10 has only one edge in one direction. Seymour's theorem gives a nowhere-zero 6-flow. Its sign orientation only guarantees out ≤ 5·in, which allows a 6-edge cut split 5:1. The hypothesis gives |f| ≤ 4, and this is what makes the 5:1 split impossible. No known unconditional argument gives the second property for cuts with 6 edges.

```lean
open Classical in
/-- Every finite bridgeless graph has an orientation in which every nonempty edge cut is
crossed in both directions, and every edge cut with at least six edges is crossed at least
twice in each direction. -/
def Result : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsBridgeless G →
    ∃ O : V → V → Prop,
      (∀ v w, O v w → G.Adj v w) ∧
      (∀ v w, G.Adj v w → (O v w ↔ ¬ O w v)) ∧
      ∀ S : Finset V,
        (1 ≤ (Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2)).card →
          1 ≤ (Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∉ S ∧ O p.1 p.2)).card ∧
          1 ≤ (Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∉ S ∧ O p.2 p.1)).card) ∧
        (6 ≤ (Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2)).card →
          2 ≤ (Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∉ S ∧ O p.1 p.2)).card ∧
          2 ≤ (Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∉ S ∧ O p.2 p.1)).card)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND
NOTES:

**Match.** In the Lean statement, each filter over ordered pairs `p.1 ∈ S, p.2 ∉ S, G.Adj` counts the edges of δ(S) exactly once, so the counts are right. The first conjunct says every nonempty cut is crossed at least once in each direction. That is Robbins-type strong connectivity on each component. The second conjunct says every cut with at least 6 edges is crossed at least twice in each direction. The English says the same and nothing more. Its added remark about strong connectivity per component is a correct consequence, not an extra claim.

**From the wild part.** I checked the English argument's claim about what is known without the hypothesis:
- Robbins' theorem gives the first property.
- Seymour's 6-flow theorem plus Hoffman-type counting gives "out ≤ 5·in". That forces at least 2 crossings each way on every cut of 7 or more edges.
- So everything the Result adds beyond known theorems is that some single orientation never splits a 6-edge cut 5:1, while also satisfying the other properties.
- That step uses |f| ≤ 4, which is exactly where 5-flow is stronger than 6-flow. The hypothesis is doing real work, not decoration, and the Result is a weakening of it, not a restatement.

**The risk.** The Result is a cut-orientation condition strictly between "has a 6-flow" and "has a 5-flow". The second property only matters for 6-edge cuts that are not covered in other ways:
- Cuts whose parts are separated by smaller cuts can be combined from those smaller cuts.
- Cuts with local edge-connectivity of at least 4 are handled by Nash-Williams' well-balanced orientations.
- The cuts left over (6 edges, both sides connected, all local connectivities ≤ 3) are not handled by anything I know of. That includes the cyclically 6-edge-connected cubic graphs that a minimal 5-flow counterexample would have to be (Kochol).

I couldn't derive the Result unconditionally from Seymour's construction (Z₂×Z₃ flow, then lifting), from Frank's orientation theory, or from Nash-Williams. That's why FROM_WILD is YES. I'm only moderately confident, though. A cleverer use of Seymour's proof or of submodular orientation theory could make this unconditional, so a hostile referee should note that possibility.

**Is it worth keeping?** It's a modest one. The derivation is the textbook sign-orientation counting, and the only payoff is ruling out 5:1 splits of 6-edge cuts. It's a correct, non-trivial conditional corollary, but a thin one.

**Searches.**
- Searched: "bridgeless graph orientation every edge cut at least 6 edges crossed at least twice each direction 5-flow conjecture". No source states this orientation property, either as a theorem or as known to be equivalent to or implied by 5-flow.
- Related results that turned up: the Hoffman ratio lemma and orientations, Kochol's reduction to cyclically 6-edge-connected cubic graphs, Seymour's 6-flow theorem, and the Jaeger circular-flow and modulo-orientation literature. Links:
  - https://dwest.web.illinois.edu/openp/tut5flow.html
  - https://arxiv.org/pdf/1412.5398
  - https://arxiv.org/pdf/1306.5645
  - https://arxiv.org/pdf/math/0607077
  - https://arxiv.org/pdf/1512.06214
  - https://en.wikipedia.org/wiki/Nowhere-zero_flow

## 9pm verification (clean Lean rebuild + separate agent)
Clean rebuild, axiom gate and kernel replay passed.

Blind reading:
## Overall

None of these four `def`s asserts anything. Each one only defines a `Prop`. `Hypothesis` and `Result` are named propositions, and nothing here proves them or assumes them. The docstrings are comments, so Lean does not check them. In particular, Lean does not check the docstring's claim that the simple-graph version is equivalent to the multigraph version.

## `IsBridgeless G`

The definition takes any type `V` in universe `Type` (finite or infinite) and any simple graph `G` on it. `IsBridgeless G` holds when:

For all `u v : V`: if `u` and `v` are adjacent in `G`, then in the graph `G` minus the single edge `{u,v}` there is a walk from `u` to `v`.

- **Ordered pairs:** the quantifier runs over ordered pairs. That causes no problem, because `Adj` is symmetric and so is reachability.
- **Diagonal:** `Adj u u` is always false, so `u = v` never needs checking.
- **Vacuous cases:** the condition is vacuously true when `G` has no edges. That includes the empty graph, edgeless graphs, and `V` being an empty type.
- **Connectivity:** the graph does not have to be connected. Isolated vertices and several components are allowed. The condition says exactly that every edge lies on a cycle.

## `HasNowhereZeroFlow G k`

Here `V` has a `Fintype` instance and `k : ℕ`. The statement says there exists a function `f : V → V → ℤ` with all four of these properties:

1. **Zero off the edges:** for all `v, w`, if `v` and `w` are not adjacent then `f v w = 0`. This includes `v = w`, so `f v v = 0`.
2. **Antisymmetry:** `f v w = −f w v` for all `v, w`.
3. **Nonzero and bounded on edges:** for every adjacent pair, `1 ≤ |f v w| ≤ k − 1`. The bound `k` is cast from ℕ to ℤ, so there is no truncation issue.
4. **Conservation:** for every vertex `v`, the sum of `f v w` over all `w : V` is 0. Non-neighbours contribute 0 to this sum.

Degenerate cases:

- **`k = 0` or `k = 1`:** condition 3 cannot hold on any edge, so the statement is true exactly when `G` has no edges. In that case `f = 0` works.
- **Edgeless graphs:** for every `k`, including `k = 0`, an edgeless graph (including an empty `V`) has such a flow.
- **`k = 5`:** each edge carries a value in {±1, ±2, ±3, ±4}. This is the standard integer nowhere-zero k-flow.
- **Choice of `Fintype` instance:** any two instances give the same `univ`, so the choice does not matter.

## `Hypothesis`

The statement: for every type `V : Type`, every `Fintype` instance on it, and every simple graph `G` on `V`, if `G` is bridgeless then `G` has a nowhere-zero 5-flow in the sense above.

- **What it covers:** this is Tutte's 5-flow conjecture restricted to simple graphs. It includes the empty graph, edgeless graphs and disconnected graphs, all of which are trivially fine.
- **Universe:** restricting to `Type` (universe 0) loses nothing, because every finite type is equivalent to some `Fin n`.
- **The docstring's multigraph claim:** this is informal but essentially right. One subdivision of each parallel edge gives a simple graph. A loop needs to be subdivided twice to become a triangle, because subdividing it once only gives a pair of parallel edges.
- **Status:** the conjecture is open, and this `def` does not assert it.

## `Result`

The statement: for every `V : Type` with a `Fintype` instance and every bridgeless simple graph `G` on `V`, there exists a relation `O : V → V → Prop` with all of these properties:

1. **Arcs are edges:** `O v w` implies `Adj v w`. So `O` is false on non-adjacent pairs and on the diagonal.
2. **Exactly one direction per edge:** for each adjacent pair, `O v w` holds if and only if `O w v` does not. Together with (1), this makes `O` exactly an orientation of `G`.
3. **Cut conditions:** for every finite set `S` of vertices (every subset of `V`, since `V` is finite), define:
   - c = the number of ordered pairs (a, b) with a ∈ S, b ∉ S and a, b adjacent. Each crossing edge is counted exactly once, so c = |δ(S)|.
   - out = the number of such pairs with `O a b`, i.e. arcs leaving S.
   - in = the number of such pairs with `O b a`, i.e. arcs entering S.

   The conditions are:
   - if c ≥ 1, then out ≥ 1 and in ≥ 1;
   - if c ≥ 6, then out ≥ 2 and in ≥ 2.

Edge cases and notes:

- **Trivial cuts:** when `S = ∅` or `S = V`, c = 0 and both conditions are vacuous. The same holds for any `S` that is a union of connected components.
- **Edgeless graphs:** `O = ⊥` (the relation that is never true) works.
- **Cuts of size 2 to 5:** only the first condition applies. Size 1 cannot occur, because the graph is bridgeless.
- **First condition alone:** this says each component is strongly oriented. That is Robbins' theorem.
- **Decidability:** `open Classical` supplies the decidability that `filter` needs on the Prop-valued `O`. Because `O` is a `Prop` rather than a `Bool`, nothing is hidden by that.

## How the two relate

`Hypothesis` implies `Result`. Take a 5-flow and orient each edge in the direction where `f` is positive. Across any cut, the total of |f| leaving equals the total entering, and each edge carries a value from 1 to 4.

- If c ≥ 1, both totals are positive, so out ≥ 1 and in ≥ 1.
- If c ≥ 6 and one side had only 1 arc, that side's total would be at most 4. Then the other side would have at most 4 arcs, giving c ≤ 5, which is a contradiction. So both sides have at least 2 arcs.

`Result` is only a weakening. By Hoffman's circulation theorem, a nowhere-zero 5-flow is equivalent to an orientation where both in and out are at least c/5 for every cut. `Result` keeps only the thresholds 1 and 2, so it does not ask for 3 in each direction when c ≥ 11, for example.

Referee:
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND

NOTES:
- **Match.** The English claim says the same thing as `Result`. Lean's version is for finite simple graphs, and the English body says "finite". "Strong orientation" matches the condition that every nonempty cut is crossed in both directions, which means each component is strongly connected. The English headline says "every bridgeless graph" and could be read as covering multigraphs. That is a small overreach but doesn't materially change the claim.
- **From the wild part.** The derivation does use the hypothesis for real: it needs |f| ≤ 4 rather than ≤ 5 to rule out a 6-edge cut split 5:1. Still, I'm voting NO, and since I'm unsure the rule says to vote NO anyway:
  - Only a tiny piece of the 5-flow conjecture is used. The first condition (every cut crossed both ways) is just Robbins' theorem, which is classical. Everything new is the single requirement "at least 2 each way on cuts of size 6 or more".
  - By Hoffman's theorem, `Result` already follows from the much weaker conjecture that every bridgeless graph has circular flow number below 6. Any r < 6 gives out(S) ≥ 6/r > 1, so out(S) ≥ 2. For cuts of size 6 to 10 that weaker statement is all you need. So `Result` sits far below the "wild" content: it is a thin shadow of the conjecture, not a test of it.
  - It is plausible that a direct argument proves it unconditionally. One route would refine Seymour's 6-flow, which is built as 3·(2-flow) + (3-flow), to avoid 5:1 splits on 6-edge cuts. Another would use Frank- or Nash-Williams-type orientation theorems for local requirements. I couldn't rule either out, and I found no known obstruction. A hostile referee shouldn't credit a result whose dependence on the conjecture may only reflect that nobody has tried to prove it directly.
  - The arithmetic from the hypothesis is routine (count the positive and negative parts of a zero net flow across the cut). The output is a weak corollary.
- **Novelty.** I searched for "bridgeless graph orientation every edge cut of size at least 6 crossed at least twice in each direction 5-flow". The nearby results were Jaeger's orientation and balanced-valuation characterisation of k-flows, Kochol's result that a minimal counterexample is cyclically 6-edge-connected, and Wikipedia's page on nowhere-zero flows. None states this cut property, so I'm reporting NOT FOUND. I'd guess it hasn't been published because nobody sees it as interesting, not because it is hard.
- **Verdict.** Not worth keeping as a showcase "consequence of the wild hypothesis". It is a sound but weak corollary. It sits strictly below an intermediate open problem (circular flow number < 6), and it may well be provable unconditionally.

Sources:
- [Nowhere-zero flow (Wikipedia)](https://en.wikipedia.org/wiki/Nowhere-zero_flow)
- [arXiv math/0607077](https://arxiv.org/pdf/math/0607077)
- [arXiv 1412.5398](https://arxiv.org/pdf/1412.5398)
- [arXiv 2305.19050](https://arxiv.org/pdf/2305.19050)
- [DeVos, biflows](https://www.sfu.ca/~mdevos/papers/biflows.pdf)
- [5-flows, odd 4 (Univr)](https://iris.univr.it/retrieve/e14ff6e5-5f7a-0209-e053-6605fe0ad24c/18_11_2015_5_Flow_odd_4_revised.pdf)
- [Intersecting 1-factors and nowhere-zero 5-flows](https://arxiv.org/pdf/1306.5645)
- [arXiv 1804.00957](https://pdf.arxiv.org/pdf/1804.00957)
- [arXiv 1512.06214](https://arxiv.org/pdf/1512.06214)
