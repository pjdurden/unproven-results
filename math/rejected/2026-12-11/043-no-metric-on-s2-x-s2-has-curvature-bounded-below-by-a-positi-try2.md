# No metric on S2 x S2 has curvature bounded below by a positive multiple of an area form

- Hypothesis: #43 S2 x S2 has no positive curvature ([file](../../hypotheses/043-s2-x-s2-has-no-positive-curvature.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [043-no-metric-on-s2-x-s2-has-curvature-bounded-below-by-a-positi-try2.lean](043-no-metric-on-s2-x-s2-has-curvature-bounded-below-by-a-positi-try2.lean)

## Result
Take any smooth Riemannian metric g on S² × S², any field h of symmetric positive definite bilinear forms on the tangent spaces (h does not have to be smooth or related to g), and any function c : S² × S² → ℝ with c > 0 everywhere. Then the curvature of g cannot satisfy the pointwise lower bound

⟨R_g(u,v)v, u⟩_g ≥ c(p) · (h_p(u,u) h_p(v,v) − h_p(u,v)²)

at every point p and for every linearly independent pair u, v.

So the sectional curvature numerator of g cannot dominate a positive multiple of the squared area of the parallelogram spanned by u and v, for any choice of reference geometry h and any positive, possibly varying, constant c(p). The case h = g, c ≡ κ is the statement that S² × S² has no metric with sectional curvature ≥ κ > 0. Here that is extended to arbitrary unrelated reference forms and arbitrary pointwise rates.

## How it follows from the hypothesis
1. **Gram determinant lemma (`area_pos`).** Let h be symmetric and positive definite, and let u, v be linearly independent. Then u ≠ 0, so h(u,u) > 0. Put w = h(u,u)·v − h(u,v)·u. Because u and v are independent and the coefficient h(u,u) of v is nonzero, w ≠ 0, so h(w,w) > 0. Expanding bilinearly and using symmetry gives h(w,w) = h(u,u)·(h(u,u)h(v,v) − h(u,v)²). Since h(u,u) > 0, the area form h(u,u)h(v,v) − h(u,v)² is strictly positive.
2. **Positivity transfer.** Suppose g, h and c satisfy the pinching bound. At each point p, keep the Christoffel field Γ that the bound provides (it is smooth on the chart target and satisfies the Koszul identity). For independent u, v, step 1 gives c(p)·area_{h_p}(u,v) > 0. The bound then gives ⟨R(u,v)v, u⟩_g > 0.
3. **Contradiction.** Step 2 shows g is a smooth Riemannian metric of positive sectional curvature on S² × S². Hypothesis says no such metric exists, so no triple (g, h, c) satisfies the bound.

## Why the hypothesis is needed
Without the Hopf conjecture, nothing in the statement rules out a pinched metric. The round product metric has sectional curvature zero on mixed planes, so it does not fit the bound, and there is no elementary obstruction to some other metric fitting it. A pinched metric g produces a positive curvature metric (step 2), so proving Result outright for h = g already decides whether S² × S² carries a metric with a positive lower curvature bound, which is the open question. The only extra ingredient is the strict Cauchy–Schwarz inequality for an arbitrary positive form h on independent vectors (step 1). That inequality turns the weak, reference-dependent bound into strict positivity. All the geometric content comes from the hypothesis.

```lean
open Metric

/-- The squared-area (Gram determinant) form of a bilinear form on the pair `u, v`. -/
def hopfArea (h : HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (u v : HopfV) : ℝ :=
  h u u * h v v - h u v * h u v

/-- A (not necessarily smooth) field of symmetric positive definite bilinear forms. -/
def HopfIsPosForm (h : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) : Prop :=
  (∀ x u v, h x u v = h x v u) ∧ (∀ x u, u ≠ 0 → 0 < h x u u)

/-- The curvature form of `g` dominates `c p` times the `h`-area form at every point. -/
def HopfCurvPinchedBelow (g h : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (c : HopfM → ℝ) :
    Prop :=
  ∀ p : HopfM, ∃ Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV,
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ (extChartAt HopfI p).target ∧
    HopfIsChristoffel (hopfCoordMetric g p) Γ (extChartAt HopfI p).target ∧
    ∀ u v : HopfV, LinearIndependent ℝ ![u, v] →
      c p * hopfArea (h p) u v ≤
        hopfCoordMetric g p (extChartAt HopfI p p)
          (hopfCoordCurv Γ (extChartAt HopfI p p) u v v) u

def Result : Prop :=
  ∀ (g h : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (c : HopfM → ℝ),
    HopfIsSmoothMetric g → HopfIsPosForm h → (∀ p, 0 < c p) →
      ¬ HopfCurvPinchedBelow g h c
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement says what `Result` says. For every smooth metric g, every positive-definite field h (not required to be smooth) and every positive function c, the bound c(p)·area_h(u,v) ≤ ⟨R(u,v)v,u⟩_g fails for some p and some independent pair u, v. It also correctly notes that h and c are arbitrary and that the bound is evaluated at the chart centre, exactly as in the Lean.
- **From the wild part.** `Result` is just the Hypothesis restated with an extra weakening step. The proof only uses the strict Cauchy–Schwarz inequality for h, which shows the bound implies positive curvature, and then applies the Hypothesis. That use is trivial and decorative. The two statements are also essentially equivalent. If g has positive sectional curvature, take h = g and c(p) = the minimum sectional curvature at p. That minimum is positive because the set of 2-planes at a point is compact, and you can also take c constant because S²×S² is compact. So `Result` implies the Hypothesis, and the Hypothesis implies `Result`. Generalising to "arbitrary h and c" adds nothing, since positive sectional curvature and "curvature bounded below by a positive multiple of some area form" are the same condition. Calling the extension a new contribution overstates it.
- **Novelty.** The fact that positive curvature on a closed manifold is the same as being pinched below by some κ > 0 is standard textbook material, so the reformulation is folklore. I found nothing that treats it as a separate result.
- **Searches.** Query: "Hopf conjecture S2 x S2 positive sectional curvature lower bound equivalent compact". Results: [Wikipedia: Hopf conjecture](https://www.Wikipedia.org/wiki/Hopf_conjecture), [MathWorld: Hopf Conjecture](https://mathworld.wolfram.com/HopfConjecture.html), [Amann–Kennard, Compositio](https://cambridge.org/core/services/aop-cambridge-core/content/view/C4AE46FE0B726A8C0DADC5BB7407DF52/S0010437X16008150a.pdf/on-a-generalized-conjecture-of-hopf-with-symmetry.pdf), [Cao, arXiv math/0701742](https://web3.arxiv.org/pdf/math/0701742), [arXiv 1210.0043](https://arxiv.org/pdf/1210.0043).
- **Side note.** MathWorld cites a 2026 Brendle–Hung announcement of a positively curved metric on S²×S². If that holds up, the Hypothesis is false. I could not confirm it from any other source. It does not change this verdict either way.
- **Verdict:** not worth keeping.
