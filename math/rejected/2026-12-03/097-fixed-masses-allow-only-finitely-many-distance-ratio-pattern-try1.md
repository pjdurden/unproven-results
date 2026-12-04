# Fixed masses allow only finitely many distance-ratio patterns among central configurations

- Hypothesis: #97 Finiteness of central configurations ([file](../../hypotheses/097-finiteness-of-central-configurations.md), [Lean](../../formal/H097.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [097-fixed-masses-allow-only-finitely-many-distance-ratio-pattern-try1.lean](097-fixed-masses-allow-only-finitely-many-distance-ratio-pattern-try1.lean)

## Result
Fix any number of bodies n and any positive masses. Look at all planar central configurations for those masses. For each one, record every ratio of two mutual distances, ‖x_i − x_j‖ / ‖x_k − x_l‖, for all index choices i, j, k, l. Then only finitely many different tables of ratios occur. In particular, for any fixed pairs (i, j) and (k, l), the ratio of the distance between bodies i and j to the distance between bodies k and l can take only finitely many values across all central configurations. For example, the aspect ratio of a given pair of sides is pinned to a finite list.

## How it follows from the hypothesis
1. Apply the hypothesis to n and m. This gives a finite set S of configurations such that every central configuration x is similar to some y in S.
2. Lemma `dist_similar`: suppose x i = a • R (y i) + b with a ≠ 0 and R a linear isometry. Then x i − x j = a • R (y i − y j). So ‖x i − x j‖ = |a| · ‖y i − y j‖ for every pair, with the same nonzero factor |a| for all pairs.
3. Lemma `distRatios_similar`: this common factor cancels in every ratio (`mul_div_mul_left`). So similar configurations have exactly the same table of distance ratios.
4. So every ratio table that comes from a central configuration lies in the image of S under the map `distRatios`. The image of a finite set is finite, and a subset of a finite set is finite.

## Why the hypothesis is needed
Without the finiteness claim, nothing stops the central configurations for fixed masses from forming a continuum of shapes. A continuous family of shapes would change some distance ratio continuously and give infinitely many values. Showing that no such family exists for every n and every choice of positive masses is exactly the open part of Smale's sixth problem. It is proved only for small n (n ≤ 4, and n = 5 for generic masses). The result is close to equivalent to the hypothesis, because the full table of mutual distances fixes a planar configuration up to isometry. So proving it outright for all n would essentially settle the open problem.

```lean
/-- The table of all ratios of mutual distances of a configuration. -/
def distRatios {n : ℕ} (x : Fin n → Plane) : Fin n → Fin n → Fin n → Fin n → ℝ :=
  fun i j k l => ‖x i - x j‖ / ‖x k - x l‖

/-- For any positive masses, the central configurations realize only finitely many
tables of mutual distance ratios. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    {r | ∃ x : Fin n → Plane, IsCentralConfiguration m x ∧ r = distRatios x}.Finite
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement matches the Lean `Result`: for each n and positive masses, only finitely many tables `distRatios x` come from central configurations. There are two small points, and neither is a real mismatch. First, Lean's `x/0 = 0` handles degenerate entries (k = l, or i = j) silently, while the English says "every ratio of two mutual distances" without flagging them. Second, both the hypothesis and the result are planar only (`Fin 2`), which is the standard way Smale's problem is posed. The English doesn't claim more than the Lean does.
- **From the wild part.** In effect, this result is the hypothesis said again. "Finitely many similarity classes" turns into "finitely many tables of distance ratios" just because similarity scales every distance by the same factor |a|, which cancels in each ratio. The proof writeup admits the two are "close to equivalent", since the table of mutual distances fixes a planar configuration up to isometry. The hypothesis isn't used to reach anything new. The step is a one-line change of invariant: take the image of a finite set under a function, then a subset of it. The only depth is the open problem itself, carried through unchanged. That is the "restatement" case, so the answer is NO.
- **Novelty.** Describing central configurations up to similarity by their mutual distances, normalized by scale, is the standard setup in the finiteness literature:
  - Albouy–Kaloshin's 5-body work and Hampton–Moeckel's 4-body work both use mutual-distance coordinates. Hampton–Moeckel also give a bound of 8472 for n = 4.
  - Jensen–Leykin's method works only with the rotation-invariant distances.
  - Dias shows that the mutual distances of central configurations lie in determinantal algebraic sets.

  So "finitely many classes, hence finitely many distance-ratio patterns" is folklore. Two 2026 arXiv preprints claim n = 5 for all positive masses. A Zenodo upload by Nagy claims to settle every n, but I couldn't verify it and nothing else backs it up. None of this makes the corollary new.
- **Verdict.** Not worth keeping. It's a trivial reformulation of the hypothesis, with no new consequence.

Sources:
- [Smale's 6th problem for generic masses (arXiv 2301.02305)](https://arxiv.org/html/2301.02305v2)
- [New equations for central configurations and generic finiteness (arXiv 1508.06593)](https://arxiv.org/pdf/1508.06593)
- [Smale's sixth problem for five bodies in the plane, Lean-formalized (arXiv 2610.13100)](https://arxiv.org/pdf/2610.13100)
- [Finiteness of planar central configurations of five bodies with positive masses (arXiv 2610.28168)](https://arxiv.org/pdf/2610.28168)
- [arXiv 2303.02853](https://web3.arxiv.org/pdf/2303.02853)
- [arXiv 2103.08906](https://pdf.arxiv.org/pdf/2103.08906)
- [Annali SNS article](https://journals.sns.it/index.php/annaliscienze/article/download/7364/2935/6101)
- [Zenodo: Finiteness of Central Configurations for Positive Masses (unverified)](https://zenodo.org/records/19203285/files/smale6_visualization.html)
- [Smale's problems – Wikipedia](https://en.wikipedia.org/wiki/Smale%27s_problems)
