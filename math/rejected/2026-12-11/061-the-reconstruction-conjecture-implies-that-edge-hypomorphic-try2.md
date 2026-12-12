# The reconstruction conjecture implies that edge-hypomorphic graphs with at least 3 edges have isomorphic line graphs

- Hypothesis: #61 Reconstruction conjecture ([file](../../hypotheses/061-reconstruction-conjecture.md), [Lean](../../formal/H061.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [061-the-reconstruction-conjecture-implies-that-edge-hypomorphic-try2.lean](061-the-reconstruction-conjecture-implies-that-edge-hypomorphic-try2.lean)

## Result
Two finite simple graphs G and H are edge-hypomorphic if some bijection τ from the edges of G to the edges of H makes G − e isomorphic to H − τ(e) for every edge e. Here G − e means deleting the edge e and keeping every vertex. Put another way, G and H have the same edge-deck. The result: if G has at least 3 edges and is edge-hypomorphic to H, then the line graph L(G) is isomorphic to L(H).

This is the edge-reconstruction conjecture stated in terms of line graphs. Edge reconstruction is open in general. Here the result holds only because vertex reconstruction is applied to a different graph, L(G).

## How it follows from the hypothesis
1. A graph isomorphism carries over to line graphs. An isomorphism φ : G ≅ H sends each edge {a,b} to {φa, φb}. This is a bijection on edges, and it keeps distinct edges distinct because `Sym2.map` of an injective map is injective. Two image edges share an endpoint exactly when the original edges do, because φ is injective. So φ gives L(G) ≅ L(H) (`lineIso`).
2. Deleting an edge from G is the same as deleting a vertex from L(G). The edge set of G − e is E(G) \ {e}, and two edges of G − e are adjacent in L(G − e) exactly when they are adjacent in L(G). So L(G − e) is isomorphic to the vertex-deleted subgraph L(G) − e (`lineDelIso`).
3. Take the bijection τ and the isomorphisms G − e ≅ H − τ(e). For each e, chain three isomorphisms: L(G) − e ≅ L(G − e) by step 2, then L(G − e) ≅ L(H − τe) by step 1, then L(H − τe) ≅ L(H) − τe by step 2. So τ is a hypomorphism between L(G) and L(H).
4. L(G) has |E(G)| ≥ 3 vertices. The hypothesis, applied to L(G) and L(H), gives L(G) ≅ L(H).

## Why the hypothesis is needed
Whitney's theorem says a connected graph is determined by its line graph, except that K₃ and K₁,₃ have the same line graph. Combined with that theorem, Result gives the edge-reconstruction conjecture for graphs with at least 3 edges, apart from that one swap. Edge reconstruction is open. It has only been proved for special classes, such as graphs with many edges compared to their number of vertices. Our argument works because the hypothesis is applied to L(G), not to G.

Both conditions in the statement are needed:
- **At least 3 edges.** P₃ + K₁ and 2K₂ are edge-hypomorphic: every edge-deleted subgraph of either one is K₂ + 2K₁. But their line graphs are K₂ and 2K₁, which are not isomorphic.
- **A conclusion about the line graphs, not the graphs.** K₃ + K₁ and K₁,₃ are edge-hypomorphic but not isomorphic. Their line graphs are both K₃, so the result cannot claim G ≅ H.

```lean
/-- The line graph of `G`: its vertices are the edges of `G`, and two distinct edges are
adjacent when they share an endpoint. -/
def lineG {V : Type} (G : SimpleGraph V) : SimpleGraph G.edgeSet where
  Adj e f := (e : Sym2 V) ≠ (f : Sym2 V) ∧ ∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)
  symm := by
    constructor
    intro a b h
    obtain ⟨hne, v, h1, h2⟩ := h
    exact ⟨fun h' => hne h'.symm, v, h2, h1⟩
  loopless := by
    constructor
    intro a h
    exact h.1 rfl

/-- `G` and `H` are edge-hypomorphic: some bijection `τ` between their edge sets makes each
edge-deleted subgraph `G - e` isomorphic to `H - τ e` (same edge-deck). -/
def EdgeHypomorphic {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ τ : G.edgeSet ≃ H.edgeSet, ∀ e : G.edgeSet,
    Nonempty (G.deleteEdges {(e : Sym2 V)} ≃g H.deleteEdges {((τ e) : Sym2 W)})

/-- Edge-hypomorphic finite graphs with at least 3 edges have isomorphic line graphs. -/
def Result : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    3 ≤ Nat.card G.edgeSet → EdgeHypomorphic G H → Nonempty (lineG G ≃g lineG H)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English statement matches `Result` exactly. It says: finite G and H, at least 3 edges in G, a bijection τ on edge sets with G−e ≅ H−τ(e) where only the edge is deleted, therefore L(G) ≅ L(H). It claims nothing more. It correctly avoids claiming G ≅ H, and the K₃+K₁ / K₁,₃ example shows why. The 3-edge bound is also needed, as the P₃+K₁ / 2K₂ example shows. Both examples are correct. The Lean `lineG` is the standard line graph. Using it with `Hypothesis` causes no trouble: `G.edgeSet` is a `Type` and is finite, so `Fintype` is available classically.
- **FROM_WILD: NO.** This is a special case of the hypothesis. The only real step is applying the reconstruction conjecture to the line graphs L(G) and L(H). The rest is routine bookkeeping: an isomorphism of graphs gives an isomorphism of line graphs, and deleting an edge from G is the same as deleting a vertex from L(G). Hemminger (1969) already showed that edge reconstruction for G is equivalent to vertex reconstruction for L(G). So `Result` is just the reconstruction conjecture restricted to line graphs, in a slightly weaker form, because the hypomorphism of the line graphs has to come from an edge-hypomorphism of G and H. The hypothesis is not decorative, since edge reconstruction is still open. But the rubric says to answer NO for an "instantiated / special case" use, and this is one.
- **NOVELTY: KNOWN.** That the vertex reconstruction conjecture implies the edge reconstruction conjecture is a classical result. Greenwell (1971) showed that a reconstructible graph with no isolated vertices is edge-reconstructible, and his paper cites Hemminger's equivalence: the edge problem for G holds if and only if the vertex problem for L(G) holds. Recent papers also note that the edge reconstruction conjecture is equivalent to all line graphs being vertex reconstructible, using Whitney's theorem. The Lean formalisation is tidy, but it is a textbook corollary.
- **Verdict:** Not worth keeping as a new result. At most, keep it as a formalisation exercise.
- **Search:** "Greenwell reconstruction conjecture implies edge reconstruction conjecture line graphs Hemminger".

Sources:
- [Greenwell, Reconstructing graphs, Proc. AMS 1971](https://www.ams.org/journals/proc/1971-030-03/S0002-9939-1971-0286699-3) ([pdf](https://www.ams.org/proc/1971-030-03/S0002-9939-1971-0286699-3/S0002-9939-1971-0286699-3.pdf))
- [A note on the edge reconstruction conjecture (Bull. Austral. Math. Soc.)](https://cambridge.org/core/journals/bulletin-of-the-australian-mathematical-society/article/note-on-the-edge-reconstruction-conjecture/A84EB17974204EBF6292BA81DC873B51)
- [arXiv 2402.14986](https://arxiv.org/pdf/2402.14986)
- [arXiv 2210.00338](https://arxiv.org/pdf/2210.00338.pdf)
- [The Reconstruction of Graphs, arXiv math/0503316](https://arxiv.org/pdf/math/0503316)
- [Reconstruction conjecture, Wikipedia](https://en.wikipedia.com/wiki/Reconstruction_conjecture)
