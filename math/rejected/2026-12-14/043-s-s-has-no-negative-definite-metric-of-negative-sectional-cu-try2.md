# S² × S² has no negative definite metric of negative sectional curvature

- Hypothesis: #43 S2 x S2 has no positive curvature ([file](../../hypotheses/043-s2-x-s2-has-no-positive-curvature.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [043-s-s-has-no-negative-definite-metric-of-negative-sectional-cu-try2.lean](043-s-s-has-no-negative-definite-metric-of-negative-sectional-cu-try2.lean)

## Result
Let `g` be a smooth field of negative definite symmetric bilinear forms on S² × S², written in Mathlib's charts as in the hypothesis. Suppose its Levi-Civita Christoffel symbols are given by the Koszul formula. Then the curvature form `⟨R(u,v)v,u⟩_g` cannot be strictly negative for every pair of independent tangent vectors at every point.

When `g` is negative definite, the area term `g(u,u)g(v,v) - g(u,v)²` is still positive. So the condition says that the sectional curvature `K_g = ⟨R(u,v)v,u⟩_g / (g(u,u)g(v,v) - g(u,v)²)` is negative everywhere. In the all-minus signature convention, the Result says that S² × S² has no smooth metric whose sectional curvature is negative everywhere.

## How it follows from the hypothesis
1. Suppose `g` is such a negative definite field, with Christoffel symbols `Γ` in every chart. Set `g' = -g`. Then `g'` is symmetric because `g` is, and it is positive definite because `g` is negative definite.
2. Writing a metric in a chart is linear in the metric. So the coordinate form of `g'` is minus the coordinate form of `g` (lemma `coordMetric_neg`), and its chart expression is smooth.
3. The derivative of a negated map is the negated derivative, applied to each input (lemma `fderiv_neg_apply'`). Both sides of the Koszul identity are linear in the metric, so the same `Γ` is also the Levi-Civita connection of `g'` (lemma `christoffel_neg`). The curvature `R` depends only on `Γ`, so it does not change.
4. Pairing with the metric flips the sign: `⟨R(u,v)v,u⟩_{g'} = -⟨R(u,v)v,u⟩_g > 0`. So `g'` is a smooth Riemannian metric on S² × S² with positive sectional curvature, which contradicts the hypothesis.
5. Running the same argument in the other direction gives the reverse implication.

## Why the hypothesis is needed
The theorem `reverse` proves that the Result implies the hypothesis, so the two are equivalent. Proving the Result without the hypothesis would therefore settle the Hopf conjecture for S² × S². The Result is about negative definite forms and the opposite curvature sign. It reduces to the hypothesis through a sign symmetry: the Levi-Civita connection stays the same while the curvature pairing changes sign.

```lean
/-- `g` is a smooth field of negative definite symmetric bilinear forms on `S² × S²`. -/
def HopfIsSmoothNegMetric (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) : Prop :=
  (∀ x u v, g x u v = g x v u) ∧
  (∀ x u, u ≠ 0 → g x u u < 0) ∧
  ∀ p : HopfM, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (hopfCoordMetric g p)
    (extChartAt HopfI p).target

/-- `S² × S²` carries no smooth negative definite metric whose Levi-Civita curvature
satisfies `⟨R(u,v)v,u⟩ < 0` for all independent `u, v` (negative sectional curvature). -/
def Result : Prop :=
  ¬ ∃ g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ, HopfIsSmoothNegMetric g ∧
    ∀ p : HopfM, ∃ Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV,
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ (extChartAt HopfI p).target ∧
      HopfIsChristoffel (hopfCoordMetric g p) Γ (extChartAt HopfI p).target ∧
      ∀ u v : HopfV, LinearIndependent ℝ ![u, v] →
        hopfCoordMetric g p (extChartAt HopfI p p)
            (hopfCoordCurv Γ (extChartAt HopfI p p) u v v) u < 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English headline says the same thing as the Lean `Result`: there is no smooth, symmetric, negative definite field `g` on S² × S² whose Koszul-formula connection gives ⟨R(u,v)v,u⟩_g < 0 for every independent pair (u, v). The remark about the area term is right: for a negative definite form, g(u,u)g(v,v) − g(u,v)² > 0, so "pairing < 0" does mean K_g < 0. One wording risk: the sentence "S² × S² has no smooth metric whose sectional curvature is negative everywhere" is true only under the stated all-minus sign convention. Read with the usual meaning (a positive definite metric with K < 0), it is a different statement, and a trivially true one by Cartan–Hadamard, because S² × S² is compact and simply connected. The English does state the convention, so I count this as a match.
- **FROM_WILD.** This fails. Replacing g with −g leaves the Christoffel symbols unchanged (the Koszul identity is linear in G) and flips the sign of the curvature pairing. So `Result` is just the hypothesis with g → −g, and the submission's own `reverse` theorem proves the two are equivalent. The hypothesis is used as a disguised restatement, which is exactly the case the rule excludes. Nothing new comes from the "wild" part. You learn nothing beyond the Hopf conjecture itself, now written with a sign convention most people would find misleading. Not worth keeping.
- **NOVELTY.** The statement is the Hopf product conjecture for S² × S², which is well known. The g ↦ −g sign symmetry is a routine observation and not a new result. I found no write-up that treats it as a result in its own right. Side note: MathWorld mentions an announced 2026 construction by Brendle and Hung of a positive-curvature metric on S² × S², which would disprove the hypothesis. I have not checked this against the original paper. If it holds, `Result` would also be false, since the two are equivalent.
- **Search:** "Hopf conjecture S2 x S2 positive sectional curvature negative definite metric sign reversal".

Sources:
- [Hopf conjecture ,  Wikipedia](https://www.Wikipedia.org/wiki/Hopf_conjecture)
- [Hopf Conjecture ,  MathWorld](https://mathworld.wolfram.com/HopfConjecture.html)
- [On a generalized conjecture of Hopf with symmetry (arXiv 1402.7255)](https://arxiv.org/pdf/1402.7255)
- [Positive biorthogonal curvature on S²×S² (arXiv 1210.0043)](https://arxiv.org/pdf/1210.0043)
- [Discrete Hopf (Knill)](https://legacy-www.math.harvard.edu/~knill/graphgeometry/papers/discretehopf.pdf)
