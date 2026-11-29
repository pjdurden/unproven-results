# Central configurations cannot be continuously deformed: every distance ratio stays constant

- Hypothesis: #97 Finiteness of central configurations ([file](../../hypotheses/097-finiteness-of-central-configurations.md), [Lean](../../formal/H097.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [097-central-configurations-cannot-be-continuously-deformed-every-try1.lean](097-central-configurations-cannot-be-continuously-deformed-every-try1.lean)

## Result

Fix positive masses m₁, …, mₙ. Let γ(t), for t ∈ ℝ, be a continuous one-parameter family of planar configurations, and suppose every γ(t) is a central configuration for these masses. Then for any bodies i, j and any two different bodies k ≠ l, the ratio ‖γ(t)ᵢ − γ(t)ⱼ‖ / ‖γ(t)ₖ − γ(t)ₗ‖ is the same for every t. So a continuous family of central configurations cannot change shape. It can only rescale, rotate, reflect and translate.

## How it follows from the hypothesis

1. A similarity does not change a distance ratio. Suppose xₚ = a·R(yₚ) + b with a ≠ 0 and R a linear isometry. Then ‖xₚ − x_q‖ = |a|·‖yₚ − y_q‖, so the factor |a| cancels in the ratio (lemma `distRatio_similar`).
2. The hypothesis gives a finite set S that contains a representative of every similarity class of central configurations for m. By step 1, the distance ratio of any central configuration is the ratio of some element of S. So it lies in the image of S under the ratio map, which is a finite set T ⊆ ℝ.
3. The map t ↦ ratio(γ(t)) is continuous. Each γ(t) is injective, so γ(t)ₖ ≠ γ(t)ₗ and the denominator is never zero. Every value of the map lies in T, so the map can be viewed as a continuous map from ℝ into the subtype T.
4. A finite subspace of ℝ is T1 and finite, so its topology is discrete. ℝ is connected, so a continuous map from ℝ into a discrete space is constant (`PreconnectedSpace.constant`). Taking the underlying real values gives the claimed equality.

## Why the hypothesis is needed

For general n, the open difficulty in Smale's sixth problem is ruling out a continuum of planar central configurations with positive masses. If one mass may be negative, Roberts found a continuous family of five-body central configurations that are not similar to each other. For positive masses and arbitrary n, no known result rules out such a family. Without the finiteness hypothesis, the ratio could vary continuously along such a family. The hypothesis limits the possible ratios to a finite set, and connectedness then forces the ratio to be constant.

```lean
/-- The ratio of the distance between bodies `i, j` to the distance between bodies `k, l`. -/
def distRatio {n : ℕ} (i j k l : Fin n) (x : Fin n → Plane) : ℝ :=
  ‖x i - x j‖ / ‖x k - x l‖

/-- Rigidity of central configurations: along any continuous family of central
configurations, every ratio of mutual distances is constant. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    ∀ γ : ℝ → (Fin n → Plane), Continuous γ →
      (∀ t, IsCentralConfiguration m (γ t)) →
      ∀ i j k l : Fin n, k ≠ l → ∀ s t : ℝ,
        distRatio i j k l (γ s) = distRatio i j k l (γ t)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The first paragraph of the English matches `Result`: fixed positive masses, a continuous path γ on ℝ of central configurations, and every ratio ‖γᵢ−γⱼ‖/‖γₖ−γₗ‖ with k≠l stays constant. But the English then says the family "can only rescale, rotate, reflect and translate", meaning each γ(t) is similar to γ(0). `Result` does not state that. In Euclidean space it follows from constant distance ratios, but it isn't what was formalized. The title, "cannot be continuously deformed", also says more than the formal statement. The claim goes beyond `Result`, and I'm told to answer NO when unsure, so NO.
- **FROM_WILD.** `Result` is a direct corollary of the hypothesis and is essentially equivalent to it. The proof only says: the hypothesis gives finitely many ratio values, a finite subset of ℝ is discrete, and ℝ is connected, so the ratio is constant. Nothing in it touches the mechanics. The other direction also holds by known mathematics. For fixed masses, the planar central configurations modulo similarity form a real semialgebraic set. A semialgebraic set is finite exactly when it has dimension 0, and if its dimension is positive it contains a semialgebraic arc. Along that arc the shape changes, so some distance ratio changes. So "no continuous family of central configurations" is the standard reformulation of Smale's 6th problem ("rule out a continuum"), not something new that follows from it. The proof's own section "Why the hypothesis is needed" says as much. The result restates the hypothesis, so NO.
- **NOVELTY.** The link between finiteness and the absence of continua is standard in the literature. Albouy–Kaloshin and the Moeckel line of work frame the problem as ruling out continua. Roberts' continuum at masses (1,1,1,1,−1/4) is the usual counterexample when one mass is negative. Recent preprints discuss the semialgebraic and real-sign issues directly. One caveat: the five-body case for all positive masses is now claimed proved in 2026 preprints, one with a Lean formalization, so the hypothesis's status may be open only for n ≥ 6. A Zenodo page claims a proof for all n, but I found no independent confirmation of it.
- **Verdict:** not worth keeping.
- Searches: "finiteness central configurations equivalent no continuum semialgebraic Smale sixth problem".

Sources:
- [Wikipedia: Central configuration](https://en.wikipedia.org/wiki/Central_configuration)
- [Smale's 6th problem for generic masses (arXiv 2301.02305)](https://arxiv.org/html/2301.02305v2)
- [Smale's sixth problem for five bodies in the plane, Lean-formalized (arXiv 2610.13100)](https://arxiv.org/pdf/2610.13100)
- [Finiteness of planar CCs of five bodies, positive masses (arXiv 2610.16107)](https://arxiv.org/pdf/2610.16107)
- [Finiteness of planar CCs of five bodies with positive masses (arXiv 2610.28168)](https://arxiv.org/pdf/2610.28168)
- [Six bodies, Part I (arXiv 2610.23329)](https://arxiv.org/pdf/2610.23329)
- [Nagy, Zenodo claim](https://zenodo.org/records/19203285/files/smale6_visualization.html)
