# S²×S² has no metric whose curvature dominates a positive multiple of any area form

- Hypothesis: #43 S2 x S2 has no positive curvature ([file](../../hypotheses/043-s2-x-s2-has-no-positive-curvature.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [043-s-s-has-no-metric-whose-curvature-dominates-a-positive-multi-try1.lean](043-s-s-has-no-metric-whose-curvature-dominates-a-positive-multi-try1.lean)

## Result
Fix any κ > 0, any smooth Riemannian metric g on S²×S², and any field h of symmetric, positive definite bilinear forms on the tangent spaces. The field h does not need to be smooth or even continuous. Then g's curvature cannot dominate κ times the h-area form. That is, it is impossible that at every point p, for all linearly independent u, v,

  ⟨R_g(u,v)v, u⟩_g ≥ κ · (h(u,u) h(v,v) − h(u,v)²).

Some consequences:
- No rescaling makes the sectional curvature of g at least 1.
- More generally, the unnormalized curvature numerator of g cannot be bounded below by a positive multiple of the Gram determinant of any other inner product field, however unrelated that field is to g.

## How it follows from the hypothesis
1. **Strict Cauchy–Schwarz (`gram_pos`).** Let B be a symmetric, positive definite bilinear form and let u, v be linearly independent. Then B(u,u)B(v,v) − B(u,v)² > 0. To see this:
   - u ≠ 0, so B(u,u) > 0.
   - Set w = B(u,u)·v − B(u,v)·u. Then w ≠ 0, because the coefficient of v is nonzero.
   - Expanding gives B(w,w) = B(u,u)·(B(u,u)B(v,v) − B(u,v)²).
   - B(w,w) > 0 and B(u,u) > 0, so the bracket is positive.
2. **Main argument.** Suppose g and h are as above and the domination holds. At each point p, take the Christoffel symbols Γ that the domination provides. For linearly independent u, v:
   - Step 1 applied to B = h(p) gives κ·Gram_h(u,v) > 0.
   - So ⟨R(u,v)v, u⟩ > 0.
   - So g has positive sectional curvature in the exact sense of the hypothesis, together with its smooth Levi-Civita Christoffel symbols.
3. This contradicts the hypothesis.

## Why the hypothesis is needed
The Result rules out a family of curvature conditions on metrics of S²×S², one for each choice of κ and h. Each condition is a quantitative form of positive curvature. Mathlib has no curvature theory, and the claim that S²×S² has no such metric is not otherwise known. The only route to it is the Hopf conjecture.

```lean
open Metric

/-- Gram determinant `B(u,u)B(v,v) - B(u,v)^2` of a bilinear form (squared area of the
parallelogram spanned by `u, v`). -/
def hopfGram (B : HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (u v : HopfV) : ℝ :=
  B u u * B v v - B u v * B u v

/-- The curvature of `g` dominates `κ` times the area form of `h` at every point. -/
def HopfCurvDominates (g h : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (κ : ℝ) : Prop :=
  ∀ p : HopfM, ∃ Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV,
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ (extChartAt HopfI p).target ∧
    HopfIsChristoffel (hopfCoordMetric g p) Γ (extChartAt HopfI p).target ∧
    ∀ u v : HopfV, LinearIndependent ℝ ![u, v] →
      κ * hopfGram (h p) u v ≤ hopfCoordMetric g p (extChartAt HopfI p p)
            (hopfCoordCurv Γ (extChartAt HopfI p p) u v v) u

def Result : Prop :=
  ∀ κ : ℝ, 0 < κ → ∀ g h : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ,
    HopfIsSmoothMetric g → (∀ x u v, h x u v = h x v u) →
    (∀ x u, u ≠ 0 → 0 < h x u u) → ¬ HopfCurvDominates g h κ
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement fits Result. It covers every κ > 0, smooth g, and pointwise symmetric positive-definite h with no regularity assumed. The domination inequality is ⟨R(u,v)v,u⟩_g ≥ κ·Gram_h(u,v) for linearly independent u, v, using the same chart, Christoffel and curvature conventions as the Hypothesis. The "consequences" bullets are fair restatements. The claim that "the only route is the Hopf conjecture" is commentary, not part of the claim.
- **Not from the wild part (trivial weakening, equivalent to a restatement).** The proof only uses that Gram_h(u,v) > 0 for independent u, v (strict Cauchy–Schwarz). So domination implies ⟨R(u,v)v,u⟩ > 0, which is exactly HopfPositiveSectional, and the Hypothesis then finishes it. Result just adds a stronger premise in front of the Hypothesis. It is also equivalent to the Hypothesis: S²×S² is compact, so a positively curved g has sectional curvature ≥ some κ > 0, and then g dominates κ·Gram_g. So Result with h = g gives back the Hypothesis. Letting h be arbitrary or non-smooth adds nothing, because only positivity of Gram_h at each point is used. The Hypothesis appears only as a black box. No content beyond "S²×S² has no positive-curvature metric" is used or obtained. This is the Hopf conjecture repackaged.
- **Novelty.** It is the Hopf conjecture (positive-curvature case for S²×S²) in its standard "K ≥ κ > 0" form, which is equivalent by compactness. One search, "Hopf conjecture S2 x S2 positive sectional curvature…", found the standard references (Wikipedia, MathWorld, Hsiang–Kleiner and Amann–Kennard on versions with symmetry). Nothing presents this as a separate result, because it isn't one. Side note: the search summary says MathWorld reports a 2026 announcement by Brendle and Hung of a positively curved metric on S²×S². That would refute the Hypothesis itself. I didn't open the MathWorld page or find a published source, so treat this as unverified. Either way the verdict is the same: if the Hypothesis is false, Result is false too (take h = g), and if it is true, Result is a trivial weakening of it.
- **Verdict:** don't keep it. It is a restatement of the hypothesis with no new mathematics.

Sources:
- [Hopf conjecture – Wikipedia](https://www.Wikipedia.org/wiki/Hopf_conjecture)
- [Hopf Conjecture – MathWorld](https://mathworld.wolfram.com/HopfConjecture.html)
- [On a generalized conjecture of Hopf with symmetry (Amann–Kennard)](https://arxiv.org/pdf/1402.7255)
- [Positive biorthogonal curvature on S²×S²](https://arxiv.org/pdf/1210.0043)
