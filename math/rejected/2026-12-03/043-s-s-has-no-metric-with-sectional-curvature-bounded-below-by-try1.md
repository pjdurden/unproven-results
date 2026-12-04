# S² × S² has no metric with sectional curvature bounded below by a positive constant

- Hypothesis: #43 S2 x S2 has no positive curvature ([file](../../hypotheses/043-s2-x-s2-has-no-positive-curvature.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [043-s-s-has-no-metric-with-sectional-curvature-bounded-below-by-try1.lean](043-s-s-has-no-metric-with-sectional-curvature-bounded-below-by-try1.lean)

## Result
Take any smooth Riemannian metric g on S² × S², any constant δ > 0, and any choice of smooth Levi-Civita Christoffel symbols in the charts. Then some point p has a 2-plane, spanned by linearly independent u and v, where ⟨R(u,v)v, u⟩ is strictly less than δ times the squared area of the parallelogram spanned by u and v. In other words, the sectional curvature K(u,v) = ⟨R(u,v)v,u⟩ / (|u|²|v|² − ⟨u,v⟩²) is below δ somewhere. So no smooth metric on S² × S² is positively pinched (K ≥ δ > 0 everywhere), and the infimum of sectional curvature over all points and planes is at most 0 for every metric.

## How it follows from the hypothesis
1. Suppose the conclusion fails for g, δ and Γ. Then at every point p and for every independent pair u, v we have δ · (g_p(u,u) g_p(v,v) − g_p(u,v)²) ≤ ⟨R(u,v)v, u⟩, with the curvature taken at the center of the chart at p.
2. Strict Cauchy–Schwarz (lemma `gram_pos`). Let B = g_p, which is symmetric and positive definite, and let u, v be linearly independent. Then u ≠ 0, so a = B(u,u) > 0. The vector w = −B(u,v)·u + a·v is nonzero, because its coefficient on v is a ≠ 0. Expanding gives B(w,w) = a · (B(u,u)B(v,v) − B(u,v)²). Since B(w,w) > 0 and a > 0, the Gram determinant is strictly positive.
3. Steps 1 and 2 together give 0 < δ · Gram ≤ ⟨R(u,v)v,u⟩ for every independent pair at every point. So the Christoffel fields Γ_p are witnesses that g has positive sectional curvature in the sense of `HopfPositiveSectional`.
4. That contradicts the hypothesis.

## Why the hypothesis is needed
S² × S² is compact, so a metric of positive sectional curvature would have its curvature bounded below by some δ > 0. That makes the Result equivalent to the Hopf conjecture for S² × S², which is open. Nothing in the proof uses any geometry of S² × S² beyond the hypothesis itself; the only extra work is strict Cauchy–Schwarz, which turns "curvature numerator at least δ times area squared" into strict positivity.

```lean
/-- Squared area of the parallelogram spanned by `u, v` in the metric `g` at `p`. -/
def hopfArea2 (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (p : HopfM) (u v : HopfV) : ℝ :=
  g p u u * g p v v - g p u v ^ 2

/-- Every smooth metric on `S² × S²` has, for each `δ > 0`, a plane whose sectional
curvature is below `δ`: there is no positive lower curvature bound. -/
def Result : Prop :=
  ∀ g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ, HopfIsSmoothMetric g →
    ∀ δ : ℝ, 0 < δ →
    ∀ Γ : HopfM → HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV,
      (∀ p, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Γ p) (extChartAt HopfI p).target ∧
        HopfIsChristoffel (hopfCoordMetric g p) (Γ p) (extChartAt HopfI p).target) →
      ∃ (p : HopfM) (u v : HopfV), LinearIndependent ℝ ![u, v] ∧
        hopfCoordMetric g p (extChartAt HopfI p p)
            (hopfCoordCurv (Γ p) (extChartAt HopfI p p) u v v) u
          < δ * hopfArea2 g p u v
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says what Result says. For every smooth metric g, every δ > 0 and every compatible choice of Christoffel fields Γ, some point has an independent pair u, v whose curvature numerator ⟨R(u,v)v,u⟩ (taken at the chart centre) is below δ·(|u|²|v|²−⟨u,v⟩²). That means no metric has K ≥ δ > 0, so inf K ≤ 0. Two small points: Result quantifies over Γ but the Hypothesis has an existential, and the curvature is evaluated only at the chart centre. Since Levi-Civita Christoffel symbols are unique on the open chart target, neither point changes the meaning.
- **From the wild part: no, because Result is a restatement.** On a compact manifold, positive sectional curvature and "K ≥ δ for some δ > 0" are the same thing: the Grassmannian of 2-planes is compact and K is continuous on it. So Result is just the Hopf S²×S² conjecture rewritten as "not pinched below by a positive constant." The submission says so itself ("That makes the Result equivalent to the Hopf conjecture"). The Lean proof only unfolds definitions and adds strict Cauchy–Schwarz (the Gram determinant is positive) to turn δ·Gram ≤ numerator into 0 < numerator. That is bookkeeping. No new mathematics is drawn from the hypothesis.
- **Novelty.** It is just the known conjecture in a different form, so it is not new.
- **Bigger problem: the hypothesis may now be false.** An August 2026 preprint by Brendle and Hung, arXiv:2608.19068, "A metric on S²×S² with positive sectional curvature," claims to build such a metric as a perturbation of a Cheeger–Müter metric. MathWorld's Hopf Conjecture page reports the same. I only saw search summaries, not the paper itself, and found no independent confirmation or peer review. If the construction is right, both Hypothesis and Result are false, and the implication is true only vacuously. That makes it even less worth keeping.
- Searches I ran: "Hopf conjecture S2 x S2 … bounded below positive constant compact equivalent" and "Brendle Hung positive sectional curvature S^2 x S^2 2026".
- Verdict: discard. It is a restatement of the hypothesis, and the hypothesis may have been refuted.

Sources:
- [Hopf conjecture (Wikipedia)](https://www.Wikipedia.org/wiki/Hopf_conjecture)
- [MathWorld: Hopf Conjecture](https://mathworld.wolfram.com/HopfConjecture.html)
- [Brendle–Hung, A metric on S²×S² with positive sectional curvature (arXiv:2608.19068)](https://arxiv.org/pdf/2608.19068)
- [Almost Positive Sectional Curvature with Bounded Geometry on S²×S² (arXiv:2608.20888)](https://arxiv.org/pdf/2608.20888)
- [MathWorld: Cheeger–Müter Metric](https://mathworld.wolfram.com/Cheeger-MueterMetric.html)
- [Bettiol, Positive biorthogonal curvature on S²×S² (arXiv:1210.0043)](https://arxiv.org/pdf/1210.0043)
- [On a generalized conjecture of Hopf with symmetry (arXiv:1402.7255)](https://arxiv.org/pdf/1402.7255)
- [Ziller survey](https://www2.math.upenn.edu/~wziller/papers/SurveyMexico.pdf)
