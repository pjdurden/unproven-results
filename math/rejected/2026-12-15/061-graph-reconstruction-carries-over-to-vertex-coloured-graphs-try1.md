# Graph reconstruction carries over to vertex-coloured graphs with any set of colours

- Hypothesis: #61 Reconstruction conjecture ([file](../../hypotheses/061-reconstruction-conjecture.md), [Lean](../../formal/H061.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [061-graph-reconstruction-carries-over-to-vertex-coloured-graphs-try1.lean](061-graph-reconstruction-carries-over-to-vertex-coloured-graphs-try1.lean)

## Result

Let G and H be finite simple graphs on at least 3 vertices, with vertices coloured arbitrarily from any set C, finite or infinite. No relation between colours and edges is assumed. A coloured card is obtained by deleting one vertex and keeping the remaining graph with its colours. The card does not record the colour of the deleted vertex or how that vertex was attached.

Result: if G and H have the same coloured cards, matched up by some bijection of the vertices, then there is an isomorphism from G to H that preserves every colour.

For example, with two colours read as "has a loop" and "has no loop", this says that finite graphs with loops allowed are reconstructible.

## How it follows from the hypothesis

The hypothesis concerns uncoloured graphs. Applied directly to G and H it gives an isomorphism, but one that may scramble the colours. The proof encodes colours as edges to extra vertices. The difficulty is that this creates new cards, which the coloured deck does not supply.

1. **Coding colours by numbers.** Only finitely many colours occur, so choose a map e from C to the natural numbers that is injective on the colours used.
2. **The gadget graph.** Let n be the number of vertices. For a finite set F of natural numbers, let G[F] be G together with one new vertex for each x in F. New vertices are pairwise non-adjacent, and x is joined to v exactly when x < (n+1)(e(colour of v)+1).
3. **Cards at old vertices.** Deleting an old vertex v from G[F] gives (G - v)[F]. The coloured cards of G and H at v are isomorphic with colours preserved, so this isomorphism extends to the gadget graphs.
4. **Cards at new vertices.** Deleting a new vertex x from G[F] gives G[F \ {x}]. The coloured deck does not directly give an isomorphism from this to H[F \ {x}].
5. **Bootstrapping.** Induct on the size of F. The induction hypothesis says G[F \ {x}] and H[F \ {x}] are isomorphic, which supplies the cards missing in step 4. So G[F] and H[F] are hypomorphic, and the reconstruction hypothesis makes them isomorphic. The hypothesis is used again at every size of F, starting from the empty set.
6. **Degrees reveal the colours.** Take F = {0, ..., (n+1)(B+1) - 1}, where B bounds all colour codes. An old vertex with code k has degree between (n+1)(k+1) and (n+1)(k+1) + n. A new vertex has degree at most n. These ranges are disjoint for different k.
7. **Descent.** Isomorphisms preserve degree, so the isomorphism from G[F] to H[F] sends old vertices to old vertices and preserves colour codes. It restricts to an injection between vertex sets of equal size, hence to an isomorphism from G to H, and it preserves colours because e is injective on the colours used.

## Why the hypothesis is needed

Colouring every vertex the same colour turns Result back into the reconstruction conjecture. This is proved below as `reverse`, so an outright proof of Result would settle the open conjecture.

Result is also not an instance of the hypothesis. The hypothesis says nothing about colours, and a single application of it to G and H yields only an isomorphism that ignores them. The coloured version needs one application for each size of gadget, each relying on the previous one, followed by the degree argument.

```lean
/-- A graph isomorphism from `G` to `H` that preserves the vertex colours. -/
def ColorIso {V W C : Type} (G : SimpleGraph V) (c : V → C)
    (H : SimpleGraph W) (d : W → C) : Prop :=
  ∃ φ : G ≃g H, ∀ v : V, d (φ v) = c v

/-- Two coloured graphs have the same coloured deck: some bijection `σ` matches
the coloured card `G - v` with the coloured card `H - σ v`. The colour of the deleted
vertex is not recorded, and `σ` is not assumed to respect colours. -/
def ColorHypomorphic {V W C : Type} (G : SimpleGraph V) (c : V → C)
    (H : SimpleGraph W) (d : W → C) : Prop :=
  ∃ σ : V ≃ W, ∀ v : V,
    ColorIso (G.induce ({v}ᶜ : Set V)) (fun u => c u.1)
      (H.induce ({σ v}ᶜ : Set W)) (fun u => d u.1)

/-- Every finite vertex-coloured graph on at least 3 vertices, with colours from any type,
is determined up to colour-preserving isomorphism by its coloured deck. -/
def Result : Prop :=
  ∀ (C V W : Type) [Fintype V] [Fintype W]
    (G : SimpleGraph V) (c : V → C) (H : SimpleGraph W) (d : W → C),
    3 ≤ Fintype.card V →
    ColorHypomorphic G c H d →
    ColorIso G c H d
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN

NOTES:

**Bottom line:** the result is correct and really conditional, but it was published in 1987. It is not worth keeping as a new result. Its only remaining value is as a Lean formalisation of a known theorem.

**MATCH**
- The English and `Result` agree on every point:
  - finite simple graphs with at least 3 vertices;
  - colours from an arbitrary type, with no relation assumed between colours and edges;
  - cards matched by a bijection that need not respect colours, with the deleted vertex's colour not recorded;
  - a colour-preserving isomorphism as the conclusion.
- `Result` puts the size bound only on V, but the bijection σ forces |W| = |V|.
- `C : Type` limits colours to universe 0. This is harmless, since only finitely many colours occur.
- The loops example is a fair reading: the two colours encode loop and no loop.
- The theorem `reverse` is mentioned but was not in the material I was given. It is not part of `Result`, and its content is clearly true: use a constant colouring.

**FROM_WILD**
- A constant colouring turns `Result` back into the full reconstruction conjecture. So `Result` cannot follow from known mathematics unless that open conjecture is already settled.
- The hypothesis is not decorative. It is applied to the gadget graphs G[F] at each size of F, and each step supplies the cards needed for the next.
- The hostile objection is that `Result` is equivalent to the hypothesis, so it might be called a restatement. I reject this. `Result` formally generalises the hypothesis, and the direction proved here needs a real encoding and induction. It is not a special case or an unfolding of definitions.
- The equivalence does mean that `Result` is the same conjecture in strength, not a new consequence that goes beyond it.

**NOVELTY**
- **Exact prior result:** R. Taylor, "Note on the reconstruction of vertex colored graphs", Journal of Graph Theory, 1987, DOI 10.1002/jgt.3190110107. The abstract, as quoted in the search results, says: "We show that if the Reconstruction Conjecture is true for uncolored (vertex‐monochromatic) simple graphs, then it is also true for vertex‐colored simple graphs." That is Hypothesis → Result. https://zendy.io/title/10.1002/jgt.3190110107
- **Limit of this check:** I saw the abstract only through search results. Fetching the page directly returned nothing, and I did not read the full text. I therefore cannot say whether Taylor's proof uses the same gadget, or confirm his exact conventions, such as the minimum number of vertices.
- **Earlier background:** Joseph M. Weinstein, "Reconstructing colored graphs", Pacific J. Math. 57 (1975). It defines reconstructibility for graphs with coloured nodes and edges, and proves it when each colour appears on at most three nodes. https://msp.org/pjm/1975/57-1/p33.xhtml
- **Related:** "On the Reconstruction of Graph Invariants" notes that reconstruction results can often be adapted to coloured graphs, and that Kelly's lemma works for them. https://arxiv.org/pdf/0905.1915

**Searches run**
1. "Reconstructing colored graphs", Weinstein, Pacific Journal of Mathematics
2. Reconstruction conjecture equivalent to, or implying, reconstruction of vertex-coloured graphs
3. Reconstruction of graphs with loops, and coloured vertices (no direct hit)
4. Taylor 1987, Journal of Graph Theory, vertex-colored, with the DOI
