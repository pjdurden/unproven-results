# Graphs with the same edge-deck and at least 3 edges have isomorphic line graphs

- Hypothesis: #61 Reconstruction conjecture ([file](../../hypotheses/061-reconstruction-conjecture.md), [Lean](../../formal/H061.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [061-graphs-with-the-same-edge-deck-and-at-least-3-edges-have-iso-try2.lean](061-graphs-with-the-same-edge-deck-and-at-least-3-edges-have-iso-try2.lean)

## Result

Let `G` and `H` be finite simple graphs. They are *edge-hypomorphic* if some bijection `τ` from the edges of `G` to the edges of `H` makes `G - e` isomorphic to `H - τ(e)` for every edge `e`. This is the same as saying they have the same edge-deck. If `G` has at least 3 edges and is edge-hypomorphic to `H`, then the line graphs `L(G)` and `L(H)` are isomorphic.

The bound of 3 edges cannot be lowered. `2K₂` and `P₃ + K₁` both have 2 edges. They are edge-hypomorphic because every card in either edge-deck is `K₂ + 2K₁`. Their line graphs are `2K₁` and `K₂`, which are not isomorphic.

## How it follows from the hypothesis

1. Define the line graph `lineG G`. Its vertices are the edges of `G`. Two edges are adjacent when they are distinct and share an endpoint.
2. (`lineDel`) Deleting the vertex `e` from `L(G)` gives the line graph of `G - e`, so `L(G) - e ≅ L(G - e)`. On the underlying `Sym2` values the vertex map is the identity, so adjacency carries over definitionally.
3. (`adj_map_iff`, `map_mem`, `map_inv`, `lineIso`) An isomorphism of graphs gives an isomorphism of their line graphs. A graph isomorphism `φ : G' ≅ H'` acts on edges by `Sym2.map φ`. Because `φ` is injective, this map preserves and reflects both "distinct" and "share an endpoint", so it is an isomorphism `L(G') ≅ L(H')`.
4. Let `τ` be the edge bijection and fix an edge `e`. Chaining `L(G) - e ≅ L(G - e) ≅ L(H - τe) ≅ L(H) - τe` shows that `τ` is a vertex hypomorphism between `L(G)` and `L(H)`.
5. `L(G)` has `|E(G)| ≥ 3` vertices. Applying the reconstruction hypothesis to `L(G)` and `L(H)` gives `L(G) ≅ L(H)`.

## Why the hypothesis is needed

Edge-hypomorphism does not say directly how the edges meet, and that is exactly what `L(G)` records. Proving the Result without the hypothesis would settle edge reconstruction up to line graphs. By Whitney's line graph theorem, for connected graphs other than the `K₃`/`K₁,₃` exception, that amounts to the edge reconstruction conjecture, which is open. The argument works because deleting a vertex of `L(G)` is the same as deleting an edge of `G`, so the reconstruction conjecture can be applied to the line graph instead of to `G` itself. Steps 2 and 3 use nothing open; all of the open content enters at step 5.

```lean
/-- The line graph: vertices are edges of `G`, adjacent when distinct and sharing an endpoint. -/
def lineG {V : Type} (G : SimpleGraph V) : SimpleGraph G.edgeSet where
  Adj x y := (x : Sym2 V) ≠ (y : Sym2 V) ∧ ∃ v, v ∈ (x : Sym2 V) ∧ v ∈ (y : Sym2 V)
  symm := by
    constructor
    intro x y h
    obtain ⟨h1, v, hv1, hv2⟩ := h
    exact ⟨fun h' => h1 h'.symm, v, hv2, hv1⟩
  loopless := by
    constructor
    intro x h
    exact h.1 rfl

/-- `G` and `H` have the same edge-deck: some bijection of edge sets matches every
edge-deleted subgraph up to isomorphism. -/
def EdgeHypomorphic {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ τ : G.edgeSet ≃ H.edgeSet, ∀ e : G.edgeSet,
    Nonempty (G.deleteEdges ({(e : Sym2 V)} : Set (Sym2 V)) ≃g
      H.deleteEdges ({(τ e : Sym2 W)} : Set (Sym2 W)))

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

**MATCH.** The English text says what the Lean Result says.
- Both have the same hypotheses: finite graphs, |E(G)| ≥ 3, and an edge-deck bijection τ with G−e ≅ H−τ(e).
- Both have the same conclusion: L(G) ≅ L(H).
- The sharpness example is correct and is only a side remark, not an extra claim. 2K₂ and P₃+K₁ both have edge-deck {K₂+2K₁, K₂+2K₁}, and their line graphs are 2K₁ and K₂.

**FROM_WILD.** The hypothesis is used only once, at step 5, by plugging in the single pair (L(G), L(H)). Steps 2–4 are the standard fact that removing vertex e from L(G) gives L(G−e), plus the fact that isomorphic graphs have isomorphic line graphs. So the Result is just a special case of the hypothesis: the reconstruction conjecture applied to line graphs, after a routine change of setting. The open content is real, but it comes in through a trivial specialisation. Nothing new is derived from the wild part. Under the stated rule, that is a NO.

**NOVELTY.** This is the classical observation that vertex reconstruction implies edge reconstruction.
- Hemminger (1969) showed that a graph G is edge-reconstructible iff its line graph L(G) is vertex-reconstructible.
- Greenwell, "Reconstructing graphs," Proc. AMS 30 (1971), proved that reconstructible graphs with at least 3 edges and no isolated vertices are edge-reconstructible, using that line-graph link.

The Result is the "up to line graphs" half of that argument, so it is textbook material. Searched: "Greenwell 1971 reconstruction conjecture implies edge reconstruction conjecture line graph".

Sources:
- [Greenwell, Reconstructing graphs (Proc. AMS 1971)](https://www.ams.org/journals/proc/1971-030-03/S0002-9939-1971-0286699-3)
- [PDF](https://www.ams.org/proc/1971-030-03/S0002-9939-1971-0286699-3/S0002-9939-1971-0286699-3.pdf)
- [Reconstruction conjecture – Wikipedia](https://en.wikipedia.org/wiki/Reconstruction_conjecture)
- [The Reconstruction of Graphs (survey, arXiv math/0503316)](https://arxiv.org/pdf/math/0503316)
- [A note on the edge reconstruction conjecture (Bull. Austral. Math. Soc.)](https://cambridge.org/core/journals/bulletin-of-the-australian-mathematical-society/article/note-on-the-edge-reconstruction-conjecture/A84EB17974204EBF6292BA81DC873B51)

**Verdict:** not worth keeping.
