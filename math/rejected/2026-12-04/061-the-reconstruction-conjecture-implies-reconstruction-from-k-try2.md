# The reconstruction conjecture implies reconstruction from k-vertex-deleted subgraphs whenever n ≥ k + 2

- Hypothesis: #61 Reconstruction conjecture ([file](../../hypotheses/061-reconstruction-conjecture.md), [Lean](../../formal/H061.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [061-the-reconstruction-conjecture-implies-reconstruction-from-k-try2.lean](061-the-reconstruction-conjecture-implies-reconstruction-from-k-try2.lean)

## Result

Fix any k ≥ 0. Let G and H be two simple graphs on the same finite vertex set V with |V| ≥ k + 2. Suppose that for every k-element set S ⊆ V, the graphs G − S and H − S are isomorphic. Then G and H are isomorphic.

When k = 1 this is the reconstruction conjecture, with the hypomorphism used as a labelling of the vertices. For larger k, much less information is given. Each comparison now deletes k vertices, and the only link between the comparisons is the shared labelling of V. The bound n ≥ k + 2 is sharp: if n = k + 1, every G − S is a single vertex, so the condition says nothing.

## How it follows from the hypothesis

The proof is by induction on k. The statement is quantified over all finite vertex types.

1. **k = 0.** The only 0-set is ∅, and G − ∅ is just G (`induceAll`). So G ≅ G − ∅ ≅ H − ∅ ≅ H.
2. **Step from k to k + 1.** Assume |V| ≥ k + 3 and that G − S ≅ H − S for every (k+1)-set S. Fix a vertex v. Write G' = G − v and H' = H − v. Both live on V' = V \ {v}, which has at least k + 2 vertices (`card_compl_single`).
3. Take any k-set S' ⊆ V'. The set S = {v} ∪ S' has k + 1 elements, and a vertex x lies outside S exactly when x ≠ v and x lies outside S' (`cons_facts`).
4. Deleting from an induced subgraph is the same as deleting the union from the original graph: G' − S' ≅ G − S, and likewise H' − S' ≅ H − S (`nested`). Combined with the assumption, this gives G' − S' ≅ H' − S'.
5. By the induction hypothesis applied to V', we get G − v ≅ H − v. This holds for every v.
6. So the identity map on V is a hypomorphism between G and H, and |V| ≥ 3. The reconstruction hypothesis gives G ≅ H.

The hypothesis is applied again at every level of the induction, to the graphs G − S for |S| = k, k − 1, …, 0.

## Why the hypothesis is needed

The k = 1 case of Result is equivalent to the reconstruction conjecture, and `reverse` proves this. Given a hypomorphism σ between G and H, relabel H along σ to get H.comap σ on V. Then G − v ≅ (H.comap σ) − v for every v, and Result with k = 1 gives G ≅ H.comap σ ≅ H. So proving Result outright would prove the reconstruction conjecture, which is open.

For k = n − 2, Result is easy: the 2-vertex subgraphs record every edge. For every k that is small compared with n, it is a statement stronger than the conjecture. It follows only because reconstruction can be applied over and over, to smaller and smaller vertex-deleted graphs.

```lean
/-- Two graphs on the same finite vertex set with at least `k + 2` vertices, whose
subgraphs obtained by deleting any `k`-set `S` of vertices are pairwise isomorphic,
are isomorphic. -/
def Result : Prop :=
  ∀ (k : ℕ) (V : Type) [Fintype V] (G H : SimpleGraph V),
    k + 2 ≤ Fintype.card V →
    (∀ S : Finset V, S.card = k →
      Nonempty (G.induce ((S : Set V)ᶜ) ≃g H.induce ((S : Set V)ᶜ))) →
    Nonempty (G ≃g H)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND

NOTES:

**Match.** The English statement fits Result. Both cover any k ≥ 0, one vertex set V shared by G and H, |V| ≥ k + 2, and G − S ≅ H − S for every k-set S, with the same labels used for both graphs. Both conclude G ≅ H. The remark that n ≥ k + 2 is sharp is a side comment and does not overclaim. The English is also clear that the deletions share one labelling, so it does not claim the much harder reconstruction from the unlabelled k-deck.

**From wild: NO.** Result depends on the conjecture, but it is the conjecture restated. The write-up shows this itself. For k = 1, Result is equivalent to the Hypothesis: relabel H along σ, using `H.comap σ`. For general k, Result follows from the k = 1 case by a short induction. The induction step only uses the fact that deleting S′ from G − v gives the same graph as deleting {v} ∪ S′ from G. So Result ⇔ Hypothesis, and each direction is easy. Result is a repackaging of the conjecture: it says that when vertices are labelled, reconstructing from one deleted vertex lets you reconstruct from k deleted vertices, by repeating the one-vertex step. That is a corollary of the conjecture and adds nothing about it.

The labelled version carries much more information than the k-deck. The k-deck is the multiset of (n−k)-vertex subgraphs with no labels. Kelly showed that some graphs are not determined by their 2-vertex-deleted subgraphs (that is, the unlabelled multiset). Because of that gap, the statement "much less information is given" exaggerates the strength of Result. The shared labelling across deletions is exactly what makes the induction trivial.

**Novelty.** I ran one search: "reconstruction conjecture implies reconstruction from k-vertex-deleted subgraphs labelled induction". I found no explicit statement of the labelled-k version. The closest work concerns unlabelled k-decks: Kelly's ℓ-reconstruction conjecture (the original conjecture is the case M₁ = 3) and Manvel's work on k-decks. These are different and stronger statements. The labelled version is very likely folklore: it is a one-paragraph induction.

**Verdict.** Not worth keeping. It is equivalent to the hypothesis through easy reductions, so it carries no new mathematical content.

Sources:
- [The Reconstruction of Graphs (arXiv math/0503316)](https://arxiv.org/pdf/math/0503316)
- [arXiv 2004.05527](https://arxiv.org/pdf/2004.05527)
- [arXiv math/0512120](https://arxiv.org/pdf/math/0512120)
- [Complexity Results in Graph Reconstruction](https://arxiv.org/pdf/cs/0410021)
- [Wikipedia: Reconstruction conjecture](https://en.wikipedia.org/wiki/Reconstruction_conjecture)
