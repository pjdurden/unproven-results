# Only finitely many ratios of mutual distances occur among central configurations

- Hypothesis: #97 Finiteness of central configurations ([file](../../hypotheses/097-finiteness-of-central-configurations.md), [Lean](../../formal/H097.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [097-only-finitely-many-ratios-of-mutual-distances-occur-among-ce-try1.lean](097-only-finitely-many-ratios-of-mutual-distances-occur-among-ce-try1.lean)

## Result

Fix any number of bodies n and any positive masses. Collect every number that can be written as
‖x i − x j‖ / ‖x k − x l‖,
where x is a planar central configuration for those masses and i, j, k, l are any body indices. This collection of real numbers is finite.

So, for fixed masses, central configurations can only have finitely many aspect ratios. This covers ratios such as longest side to shortest side, or the distance between two given bodies divided by the distance between two others. Lean's convention x/0 = 0 is used, so the zero-denominator cases add at most the value 0.

## How it follows from the hypothesis

1. A similarity x i = a • R(y i) + b, with a ≠ 0 and R a linear isometry, multiplies every mutual distance by the same factor. The difference (a • R(y p) + b) − (a • R(y q) + b) equals a • R(y p − y q), so its norm is |a| · ‖y p − y q‖ (lemma `dist_similar`).
2. Because |a| ≠ 0, it cancels in every ratio of two mutual distances. So distRatio is a similarity invariant (lemma `distRatio_similar`).
3. Apply the hypothesis to n and m. This gives a finite set S of representatives such that every central configuration is similar to some y in S.
4. For each y in S, there are only finitely many index quadruples (i, j, k, l) in (Fin n)^4. So y contributes a finite set of ratio values, and the union over the finite set S is finite.
5. Any ratio coming from a central configuration x equals, by steps 2 and 3, the same ratio for its representative y. So it lies in that finite union.

## Why the hypothesis is needed

Mutual distances determine a planar configuration up to isometry. Their ratios therefore determine it up to similarity. So, for n ≥ 2, finiteness of these ratio values is essentially as strong as finiteness of the similarity classes themselves. Proving the Result outright would amount to settling Smale's sixth problem for every n and every positive mass vector, which is open. Nothing in the definitions alone rules out a continuum of central configurations whose distance ratios vary continuously. Only the finiteness supplied by the hypothesis does.

```lean
/-- Ratio of the distance between bodies `i, j` to the distance between bodies `k, l`. -/
def distRatio {n : ℕ} (x : Fin n → Plane) (i j k l : Fin n) : ℝ :=
  ‖x i - x j‖ / ‖x k - x l‖

/-- For every choice of positive masses, only finitely many real numbers occur as a ratio
of two mutual distances in some planar central configuration. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    {r : ℝ | ∃ x : Fin n → Plane, IsCentralConfiguration m x ∧
        ∃ i j k l : Fin n, r = distRatio x i j k l}.Finite
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches the Lean Result. It is the set of all distance ratios ‖xᵢ−xⱼ‖/‖xₖ−xₗ‖ over all planar central configurations for fixed positive masses, and it says that set is finite. It also correctly notes that the x/0 = 0 convention only adds the value 0, which comes from k = l because x is injective. It doesn't claim more than the Lean statement.
- **From wild: no, because this is a restatement.** Distance ratios don't change under similarity, so the proof just takes the finite set of representatives the hypothesis provides and lists their finitely many ratios. That step is routine. The writeup's own "Why the hypothesis is needed" section admits that, for n ≥ 2, finiteness of these ratios is about as strong as finiteness of the similarity classes. Mutual distances determine a planar configuration up to isometry, so their ratios determine it up to similarity. So the Result is Smale's 6th problem in different coordinates, not a new consequence of it. It also adds nothing where the problem is already solved. For n ≤ 4 it is a theorem: Euler/Lagrange for n = 3, Hampton–Moeckel for n = 4. For n = 5 it holds for generic masses (Albouy–Kaloshin). The hypothesis is only used to pick representatives, so its use is trivial.
- **Novelty: known.** The finiteness literature, including Albouy–Kaloshin and its follow-ups, works with normalized configurations written in terms of mutual distances. Counting configurations up to similarity and counting normalized ratios of mutual distances is the standard equivalent way to state the problem. I ran one search on Albouy–Kaloshin and mutual distances; no snippet spelled out the mutual-distance reformulation, so the equivalence rests on the argument above, not on a quoted source.
- **Verdict:** not worth keeping. It is a disguised restatement of the hypothesis.

Sources:
- [Albouy–Kaloshin, Finiteness of central configurations of five bodies in the plane (Annals 2012)](https://annals.math.princeton.edu/2012/176-1/p10)
- [On the finiteness of four-body central configurations (arXiv 2103.08906)](https://arxiv.org/pdf/2103.08906)
- [Toward finiteness of central configurations for the planar six-body problem (arXiv 2303.02853)](https://arxiv.org/pdf/2303.02853)
- [Finiteness of planar central configurations of five bodies with positive masses (arXiv 2610.28168)](https://arxiv.org/pdf/2610.28168)
