# Finitely many mutual distance ratios among central configurations

- Hypothesis: #97 Finiteness of central configurations ([file](../../hypotheses/097-finiteness-of-central-configurations.md), [Lean](../../formal/H097.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [097-finitely-many-mutual-distance-ratios-among-central-configura-try1.lean](097-finitely-many-mutual-distance-ratios-among-central-configura-try1.lean)

## Result
Take any number n of bodies and any positive masses. For a configuration x, record every ratio of two mutual distances, ‖x i − x j‖ / ‖x k − x l‖, as one table indexed by (i, j, k, l). Over all planar central configurations of these masses, only finitely many such tables occur. In particular, each single ratio, such as the ratio between the longest and shortest side, can take only finitely many values across all central configurations of the given masses.

## How it follows from the hypothesis
1. A similarity has the form y i = a·R(x i) + b, where R is a linear isometry and a ≠ 0. Under it every mutual distance is multiplied by the same factor: ‖y i − y j‖ = |a|·‖x i − x j‖. The translation b cancels, a factors out, and R preserves the norm (lemma `dist_eq`).
2. Because |a| ≠ 0, this common factor cancels in every ratio. So similar configurations have the same table of distance ratios (lemma `similar_ratio`).
3. The hypothesis gives a finite set S such that every central configuration is similar to some member of S. By step 2, the table of any central configuration equals the table of that member.
4. So the set of tables lies inside the image of the finite set S under the table map, and that image is finite (`main`).

## Why the hypothesis is needed
Without finiteness up to similarity, nothing stops a continuous family of pairwise non-similar central configurations. Such a family could change its distance ratios continuously, and the ratios would then take infinitely many values. Ruling this out for every n and every choice of positive masses is the open part of Smale's sixth problem. It is known only for small n, or for generic masses when n = 5. Nothing in the definition of a central configuration bounds the number of ratio values by itself. The finiteness has to come from the rigidity that the hypothesis asserts.

```lean
/-- The table of all ratios of mutual distances of a configuration. -/
def distRatio {n : ℕ} (x : Fin n → Plane) (i j k l : Fin n) : ℝ :=
  ‖x i - x j‖ / ‖x k - x l‖

/-- For positive masses, central configurations realize only finitely many
tables of mutual distance ratios. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    {f : Fin n → Fin n → Fin n → Fin n → ℝ |
      ∃ x : Fin n → Plane, IsCentralConfiguration m x ∧ f = distRatio x}.Finite
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English says what `Result` says: for every n and every choice of positive masses, only finitely many functions (i,j,k,l) ↦ ‖xᵢ−xⱼ‖/‖xₖ−xₗ‖ come from planar central configurations. The "in particular, each single ratio" sentence follows directly from that. The longest/shortest-side example goes a little further, since it takes a max and a min over entries of the table, but it still follows from finitely many tables. The 0/0 = 0 convention for coincident points never comes up, because `IsCentralConfiguration` requires `Injective x`. No overclaim.
- **FROM_WILD = NO. The result is just the hypothesis restated.** Distance-ratio tables are a complete invariant of a configuration up to similarity. Step 1 only uses the easy direction: similar configurations have equal tables. The converse also holds. In Euclidean space, the mutual distances fix a configuration up to isometry, so the ratio table fixes it up to similarity. So "finitely many tables" and "finitely many similarity classes" are the same statement, and `Result` is equivalent to `Hypothesis`. The proof only pushes S through the similarity-invariant map `distRatio`. It uses the hypothesis directly, but only as a change of coordinates, with no new mathematical content. Note also that the field already works in these coordinates: since Dziobek, central configurations have usually been parametrized by mutual distances, e.g. the Albouy–Chenciner equations and Hampton–Moeckel's four-body finiteness proof. That makes "finitely many distance-ratio tables" the standard reading of Smale's 6th problem, not a corollary of it. It also adds no information in the cases already proved (n ≤ 4; n = 5 for generic masses), and gives nothing unconditional anywhere else.
- **NOVELTY.** In the literature, finiteness of central configurations is stated and proved in mutual-distance coordinates, so this reformulation is standard. I found no separate paper stating "finitely many distance-ratio tables" as a corollary, because nobody would publish one; it is the definition of the problem in other coordinates. One web search was run: "finiteness central configurations mutual distances normalized Albouy Kaloshin Hampton Moeckel".
  - Dias, *New equations for central configurations and generic finiteness*: https://arxiv.org/pdf/1508.06593 (mutual distances of a central configuration lie in a determinantal set; traces mutual-distance variables back to Dziobek)
  - Albouy–Kaloshin, *Finiteness of central configurations of five bodies in the plane*, Annals 176(1), 2012: https://annals.math.princeton.edu/2012/176-1/p10
  - https://ar5iv.arxiv.org/html/1811.08681 (Hampton–Moeckel BKK finiteness for n = 4, mutual-distance formulation)
  - Problem statement: https://en.wikipedia.org/wiki/Central_configuration
- **Verdict:** not worth keeping. The result is the hypothesis in mutual-distance coordinates.
