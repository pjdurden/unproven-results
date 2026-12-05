# S² × S² has no metric with sectional curvature bounded below by a positive constant

- Hypothesis: #43 S2 x S2 has no positive curvature ([file](../../hypotheses/043-s2-x-s2-has-no-positive-curvature.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [043-s-s-has-no-metric-with-sectional-curvature-bounded-below-by-try1.lean](043-s-s-has-no-metric-with-sectional-curvature-bounded-below-by-try1.lean)

## Result
Fix any κ > 0. No smooth Riemannian metric on S² × S² has sectional curvature at least κ. In the coordinates of the frozen statement, this means no metric satisfies, at every point and for every pair of linearly independent tangent vectors u, v,

⟨R(u,v)v, u⟩ ≥ κ · (|u|²|v|² − ⟨u,v⟩²).

Taking κ = 1 gives a special case: S² × S² carries no metric with K ≥ 1. The round 4-sphere does carry such a metric.

## How it follows from the hypothesis
1. **The coordinate metric at the chart center is g itself.** The chart inverse sends the center back to p. The transition map `chart_p ∘ chart_p⁻¹` equals the identity on the chart target, which is a neighbourhood of the center because the model has no boundary. So its derivative there is the identity. Therefore `hopfCoordMetric g p (chart p p) = g p` (lemma `coord_center`).
2. **The Gram determinant is strictly positive (strict Cauchy–Schwarz).** Take a symmetric, positive definite bilinear form B and linearly independent u, v. Set a = B(u,u) > 0 and c = B(u,v), and let w = a·v − c·u. Then w ≠ 0 by linear independence, and B(w,w) = a·(B(u,u)B(v,v) − B(u,v)²). Since B(w,w) > 0 and a > 0, the Gram determinant is positive (lemma `gram_pos`).
3. **A positive lower bound forces positive curvature.** Suppose g has curvature at least κ > 0. By steps 1 and 2, at every point and for every independent u, v, the curvature term ⟨R(u,v)v,u⟩ is at least κ times a positive Gram determinant, so it is strictly positive. The same Christoffel field Γ then shows that g has positive sectional curvature.
4. The hypothesis says no smooth metric with positive sectional curvature exists. So no metric with curvature at least κ exists either.

## Why the hypothesis is needed
On a compact manifold, positive sectional curvature has a positive minimum over the bundle of 2-planes. Rescaling the metric by a constant c divides sectional curvature by c. So "some metric with K > 0" and "some metric with K ≥ κ" are equivalent for every fixed κ > 0. Proving Result outright would therefore settle the Hopf conjecture for S² × S², which is open. Known methods give no such bound: S² × S² has metrics with nonnegative curvature and with positive Ricci curvature, and neither condition implies a positive lower bound on sectional curvature. The converse (Result implies Hypothesis) needs this compactness and scaling argument, so it is not formalized here.

```lean
open Metric

/-- `g` has sectional curvature at least `κ` at every point, measured in the chart centred
at that point: `⟨R(u,v)v,u⟩ ≥ κ (|u|²|v|² - ⟨u,v⟩²)` for independent `u, v`. -/
def HopfSectionalAtLeast (κ : ℝ) (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) : Prop :=
  ∀ p : HopfM, ∃ Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV,
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ (extChartAt HopfI p).target ∧
    HopfIsChristoffel (hopfCoordMetric g p) Γ (extChartAt HopfI p).target ∧
    ∀ u v : HopfV, LinearIndependent ℝ ![u, v] →
      κ * (hopfCoordMetric g p (extChartAt HopfI p p) u u
            * hopfCoordMetric g p (extChartAt HopfI p p) v v
            - hopfCoordMetric g p (extChartAt HopfI p p) u v ^ 2)
        ≤ hopfCoordMetric g p (extChartAt HopfI p p)
            (hopfCoordCurv Γ (extChartAt HopfI p p) u v v) u

/-- For no `κ > 0` does `S² × S²` carry a smooth metric with sectional curvature `≥ κ`. -/
def Result : Prop :=
  ∀ κ : ℝ, 0 < κ → ¬ ∃ g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ,
    HopfIsSmoothMetric g ∧ HopfSectionalAtLeast κ g
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches the Lean: for every κ > 0, no smooth metric on S²×S² has ⟨R(u,v)v,u⟩ ≥ κ·(Gram determinant) for all independent u, v, measured at the chart centre. The English adds nothing beyond that. Its "why the hypothesis is needed" section says itself that the converse is not formalized.
- **From wild: no.** Result is a direct weakening of Hypothesis. A metric with K ≥ κ > 0 already has K > 0, so Hypothesis rules it out. The only extra ingredients are trivial: the chart transition at the centre is the identity, and strict Cauchy–Schwarz makes the Gram determinant positive. The conjecture is used as a black box, once. On a compact manifold, rescaling makes Result and Hypothesis equivalent, so Result is just the Hopf S²×S² conjecture in a slightly different form. That is a restatement, not a consequence.
- **Novelty: known.** "No metric with K ≥ κ > 0" is the standard equivalent form of the Hopf conjecture for S²×S² (compactness plus scaling). Nothing here is new.
- **Warning about the hypothesis.** Searches turn up arXiv:2608.19068, Brendle–Hung (2026), "A metric on S²×S² with positive sectional curvature." It builds the metric as a third-order perturbation of a Cheeger–Müter metric. MathWorld's Hopf conjecture entry reports it, and follow-up papers already build on it: S²×S³ (arXiv:2608.22133) and S³×S³ (arXiv:2609.11980). I have not checked the proof, and at least one citing paper still calls it a preprint. If it holds, Hypothesis is false and Result is false too. The "Status: open" label is then out of date, and this implication is vacuous.
- **Searches.** "Hopf conjecture S2 x S2 positive sectional curvature open problem"; "Brendle Hung metric on S^2 x S^2 with positive sectional curvature arXiv 2026".
- **Verdict:** don't keep it. It is a trivial weakening of the hypothesis, which may now be disproved.

Sources:
- [Hopf conjecture – Wikipedia](https://en.wikipedia.org/wiki/Hopf_conjecture)
- [Hopf Conjecture – MathWorld](https://mathworld.wolfram.com/HopfConjecture.html)
- [Brendle–Hung, arXiv:2608.19068](https://arxiv.org/pdf/2608.19068)
- [Cheeger–Müter metric – MathWorld](https://mathworld.wolfram.com/Cheeger-MueterMetric.html)
- [Positive curvature on S²×S³, arXiv:2608.22133](https://arxiv.org/pdf/2608.22133)
- [Positive curvature on S³×S³, arXiv:2609.11980](https://arxiv.org/pdf/2609.11980)
- [Almost positive curvature on S²×S², arXiv:2608.20888](https://arxiv.org/pdf/2608.20888)
- [Positive biorthogonal curvature on S²×S², arXiv:1210.0043](https://arxiv.org/pdf/1210.0043)
- [Ziller survey](https://www2.math.upenn.edu/~wziller/papers/SurveyMexico.pdf)
