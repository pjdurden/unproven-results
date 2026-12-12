# Under vertex reconstruction, the edge deck of a graph determines its line graph

- Hypothesis: #61 Reconstruction conjecture ([file](../../hypotheses/061-reconstruction-conjecture.md), [Lean](../../formal/H061.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [061-under-vertex-reconstruction-the-edge-deck-of-a-graph-determi-try2.lean](061-under-vertex-reconstruction-the-edge-deck-of-a-graph-determi-try2.lean)

## Result
Let G and H be finite simple graphs, and suppose G has at least 3 edges. Call G and H *edge-hypomorphic* when there is a bijection τ from the edges of G to the edges of H such that, for every edge e, the edge-deleted graph G − e is isomorphic to H − τ(e). If G and H are edge-hypomorphic, then the line graph L(G) is isomorphic to L(H).

The line graph has the edges as its vertices. Two distinct edges are adjacent when they share an endpoint.

## How it follows from the hypothesis
1. **Deleting an edge commutes with taking line graphs.** For every edge e of G, the vertex-deleted card L(G) − e is isomorphic to L(G − e). The isomorphism sends an edge f ≠ e to the same unordered pair, now viewed as an edge of G − e. Adjacency is unchanged, because on both sides it asks whether f ≠ f' and whether f and f' share an endpoint (`deleteIso`).
2. **Graph isomorphisms induce line graph isomorphisms.** An isomorphism φ : G' ≅ H' maps each edge {a, b} to {φ a, φ b}. This is a bijection of edge sets. It preserves the relation "distinct and sharing an endpoint" because φ is injective (`edgeEquiv`, `lineIso`).
3. **An edge-hypomorphism becomes a vertex-hypomorphism of the line graphs.** For each edge e, compose three isomorphisms:
   - L(G) − e ≅ L(G − e), by step 1;
   - L(G − e) ≅ L(H − τe), by step 2;
   - L(H − τe) ≅ L(H) − τe, by step 1 again.

   So τ witnesses `Hypomorphic (L G) (L H)`.
4. **Apply the hypothesis to the line graphs.** L(G) has as many vertices as G has edges, which is at least 3. The reconstruction conjecture, applied to L(G) and L(H), gives L(G) ≅ L(H).

## Why the hypothesis is needed
The hypothesis is applied to the line graphs, not to G. Edge deletions in G become vertex deletions in L(G), so the conjecture is used on a different kind of deck.

The Result says that the edge deck determines the line graph. Without the hypothesis, this is open:
- By Whitney's line graph theorem, a connected graph other than K₃ and K₁,₃ is determined by its line graph. Away from these small exceptions, the Result is essentially the edge reconstruction conjecture.
- The edge reconstruction conjecture is unresolved. It is known only for special classes, such as dense graphs.
- G is arbitrary, so no regularity or degree-counting argument can rebuild L(G) from the edge deck.

The condition "at least 3 edges" is exactly what puts L(G) in the range of the hypothesis.

```lean
/-- The line graph on a set of unordered pairs: two distinct pairs are adjacent
when they share an endpoint. -/
def lineOn {V : Type} (S : Set (Sym2 V)) : SimpleGraph S where
  Adj e f := e ≠ f ∧ ∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)
  symm := by
    constructor
    intro e f h
    obtain ⟨h, v, h1, h2⟩ := h
    exact ⟨fun hh => h hh.symm, v, h2, h1⟩
  loopless := by
    constructor
    intro e h
    exact h.1 rfl

/-- The line graph of `G`: vertices are the edges of `G`. -/
def lineGraphOf {V : Type} (G : SimpleGraph V) : SimpleGraph G.edgeSet :=
  lineOn G.edgeSet

/-- Two graphs are edge-hypomorphic when some bijection of edge sets matches
every edge-deleted subgraph of `G` with an isomorphic edge-deleted subgraph of `H`. -/
def EdgeHypomorphic {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ τ : G.edgeSet ≃ H.edgeSet, ∀ e : G.edgeSet,
    Nonempty (G.deleteEdges {(e : Sym2 V)} ≃g H.deleteEdges {((τ e : H.edgeSet) : Sym2 W)})

def Result : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    3 ≤ Nat.card G.edgeSet →
    EdgeHypomorphic G H →
    Nonempty (lineGraphOf G ≃g lineGraphOf H)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English statement says the same thing as the Lean `Result`, no more and no less: G has at least 3 edges, an edge-hypomorphism τ sends each card G − e to a matching H − τ(e), and the conclusion is L(G) ≅ L(H). The line graph is defined the same way in both: its vertices are G's edges, and two distinct edges are adjacent when they share an endpoint. The "Why the hypothesis is needed" section is commentary and adds no extra claim.
- **FROM_WILD: NO.** The result is just the reconstruction conjecture applied to line graphs. The only real work is the standard bookkeeping fact that deleting an edge e from G gives the same graph as deleting the vertex e from L(G), up to isomorphism. That turns an edge-hypomorphism of G and H into a vertex-hypomorphism of L(G) and L(H). The hypothesis is then applied once, to that one family of graphs, so this is a special case of the conjecture. Steps 1–3 are routine facts about line graphs that would hold in any formalisation. The edge-count condition (at least 3 edges) is chosen exactly so that L(G) has at least 3 vertices.
- **NOVELTY: KNOWN.** Hemminger (1969) showed that G is edge-reconstructible exactly when L(G) is vertex-reconstructible (Lemma 1 in Greenwell's 1971 note, which credits it to Hemminger). A direct consequence is the well-known fact that the reconstruction conjecture implies the edge reconstruction conjecture. The Result is the easy direction of that standard reduction, stated at the level of line graphs. An arXiv survey (Lemma 3.6, citing [Hem69]) also says Hemminger proved a stronger version.
- Search: "Hemminger 1969 edge reconstruction equivalent vertex reconstruction of line graphs".
- Verdict: not worth keeping. It is a classical reduction (more than 50 years old) dressed up as a new consequence.

Sources:
- [Hemminger, On reconstructing a graph, Proc. AMS 1969](https://www.ams.org/proc/1969-020-01/S0002-9939-1969-0232696-4/)
- [Greenwell, Reconstructing graphs, Proc. AMS 1971 (cites Hemminger's Lemma 1)](https://www.ams.org/journals/proc/1971-030-03/S0002-9939-1971-0286699-3)
- [Greenwell 1971 PDF](https://www.ams.org/proc/1971-030-03/S0002-9939-1971-0286699-3/S0002-9939-1971-0286699-3.pdf)
- [Complexity Results in Graph Reconstruction, arXiv cs/0410021](https://arxiv.org/pdf/cs/0410021)
- [Vince, Edge reconstruction notes](https://people.clas.ufl.edu/avince/files/EReconstruction.pdf)
