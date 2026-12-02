# Every 3-coloring of the plane contains a monochromatic odd unit polygon

- Hypothesis: #66 The plane needs seven colors ([file](../../hypotheses/066-the-plane-needs-seven-colors.md), [Lean](../../formal/H066.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [066-every-3-coloring-of-the-plane-contains-a-monochromatic-odd-u-try2.lean](066-every-3-coloring-of-the-plane-contains-a-monochromatic-odd-u-try2.lean)

## Result
However you color the Euclidean plane with three colors, there is a closed polygon whose vertices all share one color, whose sides all have length 1, and whose number of sides is odd. Vertices may repeat, so the polygon is a closed walk of unit steps. Put another way, no 3-coloring of the plane makes the unit-distance graph of every color class bipartite.

Striped colorings can avoid unit equilateral triangles, but they say nothing about pentagons, heptagons or longer odd cycles. The Result says no 3-coloring avoids all of them. The question is open, and it does not follow from the known bound χ ≥ 5.

## How it follows from the hypothesis
1. Fix c : Plane → Fin 3. Let G be the graph on the plane that joins x and y when dist x y = 1 and c x = c y. The color stays the same along any walk in G.
2. In each connected component of G, pick a representative point (the `out` of its reachability class). For each point x, fix a walk in G from the representative to x. Let d x ∈ Fin 2 be the parity of that walk's length.
3. Combine c and d into the 6-coloring x ↦ 2·c(x) + d(x). The hypothesis gives points x, y at distance 1 with the same combined color. Then c x = c y, so x and y are adjacent in G, and d x = d y.
4. Adjacent points are in the same component, so they share a representative r. Walk from r to x, cross the edge to y, then walk back from y to r. This closed walk has length |w_x| + 1 + |w_y|. Since |w_x| and |w_y| have the same parity, the length is odd.
5. List the vertices of this closed walk with `getVert`. Each step is an edge of G, so it has length 1. The walk ends where it starts, and by step 1 every vertex has the starting point's color.

## Why the hypothesis is needed
The `reverse` theorem proves that the Result implies the hypothesis. Suppose some 6-coloring has no monochromatic unit pair. Apply the Result to the 3-coloring ⌊color/2⌋. This gives an odd closed unit walk inside one class of that 3-coloring. Consecutive vertices have different 6-colors but the same value of ⌊color/2⌋. So the parity bit (color mod 2) flips at every step, and a bit that flips an odd number of times cannot return to its starting value. That contradiction means any proof of the Result would also show that the plane needs seven colors, which is open. The Result is about 3-colorings and odd cycles, and the hypothesis mentions neither. The parity construction in steps 2 to 4 is what links them.

```lean
/-- Every 3-coloring of the plane contains a closed walk of odd length m whose
steps all have length 1 and whose vertices all share one color. -/
def Result : Prop :=
  ∀ c : Plane → Fin 3, ∃ m : ℕ, Odd m ∧ ∃ p : ℕ → Plane,
    p m = p 0 ∧ (∀ i < m, dist (p i) (p (i + 1)) = 1) ∧
    ∀ i ≤ m, c (p i) = c (p 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND

NOTES:
- **Match:** The English says what Result says, and no more: every 3-coloring has an odd-length closed walk with unit steps, all in one color, with vertices allowed to repeat. Saying "no 3-coloring makes every color class's unit-distance graph bipartite" is the same statement, since a graph is bipartite exactly when it has no odd closed walk. The side remarks are correct: Result is open, it does not follow from χ ≥ 5, and stripe colorings that avoid triangles don't settle it.
- **From the wild part:** No. The submission proves Result ⇔ Hypothesis itself, through the `reverse` theorem. That equivalence is the textbook fact that a graph has χ ≤ 2k exactly when its vertices split into k sets that each induce a bipartite graph. You get it by giving each of the k parts its own 2-coloring, or in the other direction by pairing up the 2k colors. Here k = 3, so "χ(plane) ≥ 7" and "every 3-coloring has a non-bipartite color class" are the same statement. The parity construction in steps 2–4 just spells out that standard pairing. Result is therefore a restatement of the hypothesis, not a consequence of it. It is open only because the hypothesis is open, and the hypothesis is used whole, with nothing added. Keeping it adds no mathematical content beyond Hadwiger–Nelson with "≥ 7" itself.
- **Novelty:** I searched for "chromatic number of the plane partition into bipartite color classes odd cycle 3-coloring monochromatic unit distance". I found no paper that states this exact form. The results were about nearby topics: Davies's work on odd distances, odd-distance graphs, and Hadwiger–Nelson bounds. The equivalence is folklore and follows immediately from the definition of chromatic number. "Not found" therefore doesn't mean the result is new in any useful sense.
- **Verdict:** Not worth keeping. It is a correct but trivial reformulation of the hypothesis.

Sources:
- [Odd distances in colourings of the plane (arXiv 2209.15598)](https://arxiv.org/pdf/2209.15598)
- [Chromatic Properties of the Euclidean Plane (arXiv 1509.03667)](https://export.arxiv.org/pdf/1509.03667)
- [Odd wheels are not odd-distance graphs (arXiv 2008.10305)](https://arxiv.org/pdf/2008.10305)
- [Coloring the Odd Distance Graph (Open Problem Garden)](https://garden.irmacs.sfu.ca/op/coloring_the_odd_distance_graph)
