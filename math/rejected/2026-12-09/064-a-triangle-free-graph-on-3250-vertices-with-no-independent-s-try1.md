# A triangle-free graph on 3250 vertices with no independent set of size 401

- Hypothesis: #64 The degree-57 Moore graph exists ([file](../../hypotheses/064-the-degree-57-moore-graph-exists.md), [Lean](../../formal/H064.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [064-a-triangle-free-graph-on-3250-vertices-with-no-independent-s-try1.lean](064-a-triangle-free-graph-on-3250-vertices-with-no-independent-s-try1.lean)

## Result
There is a triangle-free graph on 3250 vertices in which every independent set has at most 400 vertices. In Ramsey terms, R(3,401) > 3250.

## How it follows from the hypothesis
Let G be the degree-57 Moore graph given by the hypothesis.

1. **Girth gives triangle-freeness.** A triangle x, y, z would be a 3-cycle, which would make the girth at most 3. The girth is 5, so G has no triangle (`no_tri`).
2. **Girth rules out two common neighbours.** Suppose two distinct vertices u, v had two distinct common neighbours w₁ and w₂. Then u, w₁, v, w₂ would form a 4-cycle, which would make the girth at most 4 (`no_quad`). So two distinct vertices share at most one neighbour.
3. **Reduction to size exactly 401.** If some independent set had more than 400 vertices, it would contain an independent subset s of exactly 401 vertices. For each vertex v, let d(v) be the number of neighbours of v in s.
4. **First moment.** Double counting with 57-regularity gives Σ_v d(v) = 57·401 = 22857 (`hsum`). Because s is independent, d(v) = 0 for every v in s. So the 2849 vertices outside s also give a total of 22857 (`hcomp`).
5. **Second moment.** For each v, the ordered pairs of distinct members of s that are both adjacent to v number d(v)² − d(v) (`hoff`, `hcount`). Swap the order of summation. By step 2, each ordered pair (x, y) in s with x ≠ y is counted for at most one v (`hinner`). So Σ_v (d(v)² − d(v)) ≤ 401·400 (`hpair`). This gives Σ_{v∉s} d(v)² ≤ 401·400 + 22857 = 183257 (`hsq`, `hQ`).
6. **Variance contradiction.** Expanding the square:
   0 ≤ Σ_{v∉s} (d(v) − 8)² = Σ d(v)² − 16·Σ d(v) + 64·2849 ≤ 183257 − 365712 + 182336 = −119.
   This is impossible (`hexp`, final `linarith`).

## Why the hypothesis is needed
The counting in steps 4 to 6 needs a 57-regular graph with girth at least 5 on only 3250 vertices. Any graph with degree 57 and girth 5 has at least 1 + 57 + 57·56 = 3250 vertices, so this is the extreme case, and the inequality has a margin of only 119.

Proving the Result without the hypothesis would mean building an explicit triangle-free graph on 3250 vertices with no independent set of size 401. Its ratio of vertex count to independence number would be above 8.1. Small known examples are far from that ratio: the Clebsch graph gives about 3.2 and the Higman–Sims graph about 4.5. The hypothesised graph is such a witness. The diameter condition is not used.

```lean
/-- A triangle-free graph on 3250 vertices all of whose independent sets have at most
400 vertices; equivalently the Ramsey number R(3,401) exceeds 3250. -/
def Result : Prop :=
  ∃ G : SimpleGraph (Fin 3250),
    (∀ x y z : Fin 3250, G.Adj x y → G.Adj y z → ¬ G.Adj x z) ∧
    (∀ s : Finset (Fin 3250), (∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y) → s.card ≤ 400)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The Lean `Result` asks for a graph on `Fin 3250` with no triangle, in which every independent set has at most 400 vertices. That is exactly "R(3,401) > 3250", and the English adds nothing more. The triangle condition also covers repeated vertices, but `SimpleGraph` has no loops, so this changes nothing.
- **From the wild part: no.** The proof takes the hypothesised graph and drops most of what makes it special. Diameter is never used, and the low-symmetry part plays no role. What remains is a degree-57, girth-5 graph on the smallest possible number of vertices (the Moore bound). The proof then runs the standard counting argument that bounds its independence number by 400. The extra properties are thrown away rather than doing real work.
- **The Result is very likely true anyway.** The known asymptotic lower bounds, (1/4+o(1))k²/log k and the 2025 improvement to (1/3+o(1)), give about 6,700–8,900 at k=401. Both have unspecified error terms, so they don't prove R(3,401) > 3250 at this specific k. Still, the triangle-free random process on 3250 vertices should give independence number around √(2·n·log n) ≈ 230, well under 400. So the Result looks like a true statement that just hasn't been certified yet. Its truth does not really depend on the Moore graph existing; the hypothesis is only a convenient witness. I could not find an unconditional explicit witness. The disjoint-union trick would need some known small graph with more than about 8.1 vertices per unit of independence number, and the known small-k values for R(3,k) don't reach that (e.g. R(3,16) ≥ 82 gives a ratio of about 5.5). So it may be technically open, but that doesn't make the implication deep.
- **Novelty: known.** It is standard (Hoffman bound) that a degree-57 Moore graph would have 3250 vertices and independence number at most 400. The survey cited in the open-problem-garden entry states this. Calling it R(3,401) > 3250 is just a relabelling. The search turned up no paper stating it in exactly those terms, but the content adds nothing new.
- **Searches run:** R(3,k) lower-bound tables (Radziszowski's survey; the survey PDF itself would not parse), explicit triangle-free constructions (Alon's graphs are far too weak at this size), and "Moore graph 57 independence 400".
- **Sources:** [Moore graph (Wikipedia)](https://en.wikipedia.org/wiki/Moore_graph), [Open Problem Garden entry](https://openproblemgarden.org/comment/reply/160), [Faber–Keegan, still open](https://arxiv.org/abs/2210.09577), [2020 claimed non-existence proof](https://arxiv.org/abs/2010.13443), [Campos et al., R(3,k) ≥ (1/3+o(1))k²/log k](https://arxiv.org/abs/2505.13371), [Fiz Pontiveros–Griffiths–Morris](https://arxiv.org/pdf/1302.6279), [Goedgebeur–Radziszowski small R(3,k)](https://arxiv.org/pdf/1210.5826), [Radziszowski survey](https://www.combinatorics.org/files/Surveys/ds1/ds1v16-2021.pdf), [Explicit geometric Ramsey graphs](https://arxiv.org/pdf/2507.09235)
- **Verdict: not worth keeping.** It is a weakened restatement of the known α ≤ 400 bound for this graph.
