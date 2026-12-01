# Every finite graph without isolated vertices has edge labels in ±1..±4 with a nonzero net outflow of size at most 4 at every vertex

- Hypothesis: #62 Tutte 5-flow conjecture ([file](../../hypotheses/062-tutte-5-flow-conjecture.md), [Lean](../../formal/H062.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [062-every-finite-graph-without-isolated-vertices-has-edge-labels-try2.lean](062-every-finite-graph-without-isolated-vertices-has-edge-labels-try2.lean)

## Result

Let G be any finite simple graph in which every vertex has at least one neighbour. Bridges are allowed, so trees and forests without isolated vertices are included. Then G has an antisymmetric integer labelling f of its edges with these properties:

1. Every edge gets a label f(v,w) = -f(w,v) with 1 ≤ |f(v,w)| ≤ 4.
2. At every vertex v, the net outflow ∑_w f(v,w) is nonzero and has absolute value at most 4.

A nowhere-zero flow needs net outflow exactly 0 at every vertex, which cannot happen when G has a bridge. This result asks for the opposite at the vertices: net outflow is never zero, but it stays small. It holds for every graph without isolated vertices.

## How it follows from the hypothesis

1. Build the cone over G on the vertex type `Option V`. Its edges are the edges of G plus a new apex vertex `none` joined to every vertex of G.
2. Show the cone is bridgeless, using that every vertex v has a neighbour w:
   - If uv is an edge of G, the path u → apex → v avoids it.
   - For an apex edge (apex, v), the path apex → w → v avoids it, because w ≠ v.
   - For an apex edge (v, apex), the path v → w → apex avoids it.
   - The apex has no loop.
3. Apply the hypothesis to the cone. This gives a nowhere-zero 5-flow F on it.
4. Restrict F to G by setting f(u,v) = F(u,v). Then f vanishes off the edges of G and is antisymmetric, and every edge of G gets a value with 1 ≤ |f| ≤ 4.
5. Conservation at u in the cone splits the sum over `Option V` into the apex term plus the sum over V. So F(u, apex) + ∑_w f(u,w) = 0, which means ∑_w f(u,w) = -F(u, apex).
6. (u, apex) is an edge of the cone, so 0 < |F(u, apex)| < 5. Therefore the net outflow of f at u is nonzero and has absolute value at most 4.

## Why the hypothesis is needed

The result covers all graphs without isolated vertices, including graphs full of bridges, so it is not a special case of the hypothesis. The hypothesis is never applied to G itself. It is applied to the cone over G, and the conclusion comes from reading off the flow on the apex edges. The bound 4, both on the edges and at the vertices, comes from the 5-flow conjecture. The same argument with Seymour's 6-flow theorem only gives labels and net outflows up to 5. The statement is equivalent to every cone over a graph without isolated vertices having a nowhere-zero 5-flow, which is a non-trivial piece of the conjecture.

```lean
/-- Every finite graph without isolated vertices has an antisymmetric edge labelling
with values in `±1, ..., ±4` such that every vertex has nonzero net outflow of
absolute value at most `4`. -/
def Result : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), (∀ v, ∃ w, G.Adj v w) →
    ∃ f : V → V → ℤ,
      (∀ v w, ¬ G.Adj v w → f v w = 0) ∧
      (∀ v w, f v w = - f w v) ∧
      (∀ v w, G.Adj v w → 0 < |f v w| ∧ |f v w| < 5) ∧
      (∀ v, 0 < |∑ w, f v w| ∧ |∑ w, f v w| < 5)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English one-liner says the same thing as `Result`: an antisymmetric labelling that is zero off the edges, uses values in ±1..±4, and gives every vertex a net outflow of size 1..4. It applies to finite simple graphs with no isolated vertices. That part is fine. The surrounding text does make two false claims. It says the statement is "a non-trivial piece of the conjecture." It also says Seymour's 6-flow theorem "only gives up to 5." Both are wrong, as the next point shows.
- **FROM_WILD = NO. The result follows from known mathematics, so the open conjecture isn't needed.** The proof uses the cone, which is the right reduction. But cones have nowhere-zero 4-flows by a known theorem:
  - **Connected G.** The cone over G has two spanning trees that share no edge: the star from the apex, and any spanning tree of G. Jaeger proved in 1979 that a graph with two such trees has a nowhere-zero 4-flow. By Tutte's theorem that Z₄-flows and integer 4-flows are equivalent, there is an integer flow with values of size 1..3.
  - **Disconnected G.** The cone is the cones of the components glued together at the apex. A graph glued at one vertex has a nowhere-zero k-flow exactly when each piece does. Each component has at least 2 vertices because there are no isolated vertices, so the connected case covers it.
  - **Reading off the labelling.** Apply the argument's own step 5–6 readout to this 4-flow. It gives the stronger statement: edge labels in ±1..±3 and net outflow of size 1..3 at every vertex. That implies `Result` without assuming the 5-flow conjecture.
  
  So the hypothesis is only used on a special case, cones, where the conjecture is already a theorem, with room to spare. The "bound 4 comes from the 5-flow conjecture" argument is decorative.
- **NOVELTY.** Jaeger's two-spanning-tree 4-flow theorem is standard. I searched for "Jaeger two edge-disjoint spanning trees nowhere-zero 4-flow." I didn't search for the exact labelling statement. It is a short consequence of that theorem and the cone construction, and the stronger ±3 version follows directly.
- **Verdict:** not worth keeping.

Sources:
- [Spanning Triangle-trees and Flows of Graphs (arXiv 1910.05058)](https://arxiv.org/pdf/1910.05058): states Jaeger's 1979 theorem.
- [Exponentially many nowhere-zero Z3-, Z4-, Z6-flows (arXiv 1708.09579)](https://arxiv.org/pdf/1708.09579): Jaeger's argument via Z₂×Z₂.
- [DeVos et al., biflows](https://www.sfu.ca/~mdevos/papers/biflows.pdf)
- [Nowhere-zero flow (Wikipedia)](https://en.wikipedia.org/wiki/Nowhere-zero_flow)
