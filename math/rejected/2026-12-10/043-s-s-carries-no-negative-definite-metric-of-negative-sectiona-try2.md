# S²×S² carries no negative-definite metric of negative sectional curvature

- Hypothesis: #43 S2 x S2 has no positive curvature ([file](../../hypotheses/043-s2-x-s2-has-no-positive-curvature.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [043-s-s-carries-no-negative-definite-metric-of-negative-sectiona-try2.lean](043-s-s-carries-no-negative-definite-metric-of-negative-sectiona-try2.lean)

## Result
Take a smooth field `g` of symmetric bilinear forms on S²×S² that is negative definite at every point. Sectional curvature is taken in the usual normalized form, K(u,v) = ⟨R(u,v)v,u⟩_g / (g(u,u)g(v,v) − g(u,v)²). The Levi-Civita connection and curvature are computed from `g` by the Koszul formula, exactly as in the positive-definite case. Then K cannot be strictly negative on every 2-plane at every point.

## How it follows from the hypothesis
1. **Strict Cauchy–Schwarz (`expand_sq`, `gram_pos`).** Let B be a symmetric positive-definite form and u, v linearly independent. The quadratic t ↦ B(u+tv, u+tv) stays positive. Evaluating it at t = −B(u,v)/B(v,v) gives Gram_B(u,v) > 0.
2. **Negative-definite case (`gram_neg`).** Apply step 1 to −B. The Gram determinant does not change under B ↦ −B, so it is also positive for negative-definite B.
3. **Sign of the numerator.** The denominator of K is positive, so K < 0 forces ⟨R(u,v)v,u⟩_g < 0.
4. **Coordinate expression (`coord_neg`).** In every chart, the coordinate expression of −g is the negative of that of g. So −g is symmetric, positive definite and smooth.
5. **Same connection (`fderiv_neg_apply'`, `christ_neg`).** The Koszul formula is linear in G, and `fderiv` commutes with negation. So the same Γ is the Levi-Civita connection of −G, and R is unchanged.
6. **Contradiction.** ⟨R(u,v)v,u⟩_{−g} = −⟨R(u,v)v,u⟩_g > 0 for every independent pair at every point. So −g is a positively curved metric on S²×S², which the Hypothesis rules out.

## Why the hypothesis is needed
Steps 1 to 5 only turn a negative-definite, negatively curved field into a genuine metric of positive sectional curvature on S²×S². Nothing in Mathlib, and nothing local, rules out such a field. The contradiction comes from the Hopf conjecture applied to −g.

```lean
open Metric

/-- Gram determinant `B(u,u)B(v,v) - B(u,v)^2` of a bilinear form. -/
def hopfGram (B : HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (u v : HopfV) : ℝ :=
  B u u * B v v - B u v * B u v

/-- `g` is a smooth, symmetric, pointwise negative-definite field of bilinear forms. -/
def HopfIsSmoothNegMetric (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) : Prop :=
  (∀ x u v, g x u v = g x v u) ∧
  (∀ x u, u ≠ 0 → g x u u < 0) ∧
  ∀ p : HopfM, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (hopfCoordMetric g p)
    (extChartAt HopfI p).target

/-- The normalized sectional curvature `⟨R(u,v)v,u⟩ / Gram(u,v)` of `g` is strictly
negative on every plane at every point. -/
def HopfNegSectional (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) : Prop :=
  ∀ p : HopfM, ∃ Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV,
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ (extChartAt HopfI p).target ∧
    HopfIsChristoffel (hopfCoordMetric g p) Γ (extChartAt HopfI p).target ∧
    ∀ u v : HopfV, LinearIndependent ℝ ![u, v] →
      hopfCoordMetric g p (extChartAt HopfI p p)
          (hopfCoordCurv Γ (extChartAt HopfI p p) u v v) u / hopfGram (g p) u v < 0

def Result : Prop :=
  ¬ ∃ g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ, HopfIsSmoothNegMetric g ∧ HopfNegSectional g
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim matches `Result`. Result requires a smooth, symmetric, negative-definite field g. It defines the Levi-Civita connection Γ with the same Koszul formula used in the hypothesis. It takes the normalized sectional curvature ⟨R(u,v)v,u⟩_g / Gram_g(u,v), where Gram is computed from `g p`. At the chart base point the transition map is the identity, so `g p` agrees with `hopfCoordMetric g p` at that point. Result then says this quotient cannot be negative at every point and on every independent pair. The English says the same thing and nothing more.
- **FROM_WILD: NO.** Result is the Hopf conjecture with a sign flip, not a consequence of it. The map g ↦ −g is a bijection between negative-definite and positive-definite smooth fields. The Koszul formula is linear in G, so Γ and the (1,3) tensor R stay the same. Lowering an index with −g flips the sign of ⟨R(u,v)v,u⟩. The Gram determinant is quadratic in g, so it does not change. So K_{−g} = −K_g, and Result is logically equivalent to the Hypothesis, with each implying the other by this same substitution. The Lean proof only checks that the encoding respects this symmetry (`coord_neg`, `christ_neg`, `gram_neg`). It adds no new information about S²×S². This is a restatement, and the hypothesis is used in a purely instantiated way. The "negative-definite metric" setting is an artefact of the modelling, not new geometry.
- **NOVELTY: KNOWN.** Rescaling a metric by a constant c multiplies sectional curvature by 1/c, and the connection does not change. Taking c = −1 gives this result directly; it is standard semi-Riemannian sign bookkeeping. Search: "negative definite metric g -> -g sectional curvature changes sign Levi-Civita connection unchanged". It found the 1/c scaling rule on Wikipedia, stated there only for c > 0. I found no source that explicitly treats c = −1 for S²×S², and none is needed because the step is a one-line remark.
- **Verdict:** not worth keeping. It is the open conjecture restated with the metric's sign flipped.

Sources:
- [Sectional curvature – Wikipedia](https://en.wikipedia.org/wiki/Sectional_curvature)
- [Hopf conjectures – Wikipedia](https://en.wikipedia.org/wiki/Hopf_conjectures)
- [Ricci curvature – Wikipedia](https://en.wikipedia.org/wiki/Ricci_curvature)
