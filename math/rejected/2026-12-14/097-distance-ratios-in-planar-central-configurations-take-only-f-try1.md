# Distance ratios in planar central configurations take only finitely many values

- Hypothesis: #97 Finiteness of central configurations ([file](../../hypotheses/097-finiteness-of-central-configurations.md), [Lean](../../formal/H097.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [097-distance-ratios-in-planar-central-configurations-take-only-f-try1.lean](097-distance-ratios-in-planar-central-configurations-take-only-f-try1.lean)

## Result

Fix any number of bodies n and any positive masses. Pick four bodies i, j, k, l. Across all planar central configurations of these masses, the ratio ‖x_i − x_j‖ / ‖x_k − x_l‖ of two mutual distances takes only finitely many values. In other words, Newtonian gravity allows only a finite list of possible proportions between any two of the separations among the bodies.

## How it follows from the hypothesis

1. A similarity has the form x_i = a·R(y_i) + b, where a ≠ 0, R is a linear isometry and b is a translation. Under such a map every mutual distance is multiplied by the same factor |a|. The reason is that x_i − x_j = a·R(y_i − y_j), and R preserves norms. This is lemma `norm_sub_similar`.
2. So the ratio of two mutual distances does not change under similarity. Both distances pick up the same nonzero factor |a|, which cancels (`mul_div_mul_left`). This also holds when the denominator is 0, because then both sides are 0/0 = 0 in Lean.
3. The hypothesis gives a finite set S of representative configurations such that every central configuration x is similar to some y in S.
4. By step 2, the ratio for x equals the ratio for its representative y. So the set of all ratios is contained in the image of S under y ↦ ‖y_i − y_j‖ / ‖y_k − y_l‖.
5. The image of a finite set is finite, and a subset of a finite set is finite. Therefore the set of ratios is finite.

## Why the hypothesis is needed

The set of central configurations is real-algebraic. Without further information, the set of values a distance ratio takes on it could be any finite union of points and intervals. If there were a continuous family of central configurations that are not similar to each other, the ratio would generally vary continuously along it and fill an interval. Ruling that out is the substance of Smale's sixth problem. For general n, and for some exceptional positive masses when n = 5, finiteness is open. No unconditional argument is known that bounds the number of distance ratios. In the derivation, finiteness of the similarity classes is the only ingredient that turns "a semialgebraic set of ratios" into "a finite set of ratios". Everything else in the proof is the fact that similarity preserves ratios.

```lean
/-- The ratio of the distance between bodies `i` and `j` to the distance between
bodies `k` and `l`. -/
def distRatio {n : ℕ} (x : Fin n → Plane) (i j k l : Fin n) : ℝ :=
  ‖x i - x j‖ / ‖x k - x l‖

/-- For any positive masses and any choice of four bodies, the ratio of two mutual
distances takes only finitely many values over all planar central configurations. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    ∀ i j k l : Fin n,
      {r : ℝ | ∃ x : Fin n → Plane, IsCentralConfiguration m x ∧ r = distRatio x i j k l}.Finite
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English text says what the Lean `Result` says: for any n, any positive masses and any indices i, j, k, l, the ratio ‖x_i−x_j‖/‖x_k−x_l‖ takes only finitely many values over planar central configurations. It claims nothing extra. The note about 0/0 is accurate as Lean behaviour, and the degenerate cases (i=j, or k=l) are harmless.
- **From the wild part.** `Result` is not a real consequence of the hypothesis. It is the hypothesis restated in coordinates. The derivation only uses the fact that similarity preserves distance ratios, which is trivial. Worse, the implication runs both ways: if every ratio d_ij/d_01 takes finitely many values, the full list of normalized mutual distances also has finitely many possibilities. Mutual distances fix a planar configuration up to isometry, so that gives finitely many similarity classes, which is the hypothesis again. So `Result` ⇔ `Hypothesis`, the same claim in different words. It is also standard in the literature: Albouy–Kaloshin and Hampton–Moeckel state finiteness for "normalized" central configurations in mutual-distance coordinates. The "Why the hypothesis is needed" section is right that no unconditional proof exists, but that is only because `Result` is still Smale's sixth problem itself. Nothing is gained, so it is not worth keeping.
- **Novelty.** This is the standard mutual-distance form of Smale's 6th problem. Known partial results: n=4 (Hampton–Moeckel) and planar n=5 for generic masses (Albouy–Kaloshin, with a codimension-2 exceptional set of masses). Some 2026 arXiv and Zenodo items claim full results for n=5 and for all N. I have not checked those claims, and they don't change the verdict.
- **Searches.** One query: "finiteness central configurations mutual distances ratios Smale sixth problem Albouy Kaloshin Hampton Moeckel". Sources:
  - [arXiv 2301.02305](https://arxiv.org/html/2301.02305v2)
  - [Wikipedia: Smale's problems](https://en.wikipedia.org/wiki/Smale%27s_problems)
  - [arXiv 2610.13100](https://arxiv.org/pdf/2610.13100)
  - [arXiv 2610.16107](https://arxiv.org/pdf/2610.16107)
  - [arXiv 2610.28168](https://arxiv.org/pdf/2610.28168)
  - [Zenodo 19203285](https://zenodo.org/records/19203285/files/smale6_visualization.html)
