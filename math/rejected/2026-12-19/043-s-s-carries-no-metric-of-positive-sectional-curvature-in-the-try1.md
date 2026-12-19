# S² × S² carries no metric of positive sectional curvature in the opposite sign convention

- Hypothesis: #43 S2 x S2 has no positive curvature ([file](../../hypotheses/043-s2-x-s2-has-no-positive-curvature.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [043-s-s-carries-no-metric-of-positive-sectional-curvature-in-the-try1.lean](043-s-s-carries-no-metric-of-positive-sectional-curvature-in-the-try1.lean)

## Result
Take any smooth Riemannian metric g on S² × S². There is a point p with the following property. Whichever smooth Levi-Civita Christoffel field Γ you pick on the chart at p, some pair of linearly independent tangent vectors u, v at p satisfies g(R(u,v)u, v) ≥ 0. Here R(u,v)w = ∇_u∇_v w − ∇_v∇_u w, the same coordinate curvature used in the hypothesis.

Put differently, the conjecture still holds when sectional curvature uses the other common sign convention, K(u,v) = −⟨R(u,v)u, v⟩. No metric on S² × S² has g(R(u,v)u, v) < 0 for every independent pair at every point. The Lean `reverse` theorem proves the converse, so this form is equivalent to the hypothesis.

## How it follows from the hypothesis
1. (`curv_antisymm`) The coordinate curvature is antisymmetric in its first two slots: R(v,u)w = −R(u,v)w. This is a direct algebraic check on the coordinate formula.
2. (`li_swap`) If (u, v) is linearly independent, then so is (v, u). Proof: compose with the transposition of Fin 2.
3. (`main`) Assume the Result fails for some smooth metric g. Then at every point p there is a smooth Christoffel field Γ with g(R(u,v)u, v) < 0 for every independent pair.
4. Take an independent pair (u, v) and apply step 3 to the swapped pair (v, u), which is independent by step 2. This gives g(R(v,u)v, u) < 0. By step 1 and linearity of g in its first slot, that is −g(R(u,v)v, u) < 0, so g(R(u,v)v, u) > 0.
5. So the same Γ shows that g has positive sectional curvature in the sense of the hypothesis. That contradicts the hypothesis.
6. (`reverse`) The same two lemmas turn a nonnegative value of g(R(u,v)u, v) into a nonpositive value of g(R(v,u)u, v). That breaks positivity at the point p that the Result provides.

## Why the hypothesis is needed
The Result says that every smooth metric on S² × S² has a point and a plane with nonnegative curvature in the opposite sign convention. That is the same as saying no metric on S² × S² has positive sectional curvature, and the `reverse` theorem proves the two are equivalent. So proving the Result outright would prove the open Hopf conjecture for S² × S². The only extra facts used are the antisymmetry of the curvature tensor and the symmetry of linear independence, and neither says anything about which metrics exist.

```lean
/-- Every smooth metric on `S² × S²` has a point where, for every Levi-Civita Christoffel
field on the chart, some 2-plane has `g(R(u,v)u, v) ≥ 0`. -/
def Result : Prop :=
  ∀ g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ, HopfIsSmoothMetric g →
    ∃ p : HopfM, ∀ Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV,
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ (extChartAt HopfI p).target →
      HopfIsChristoffel (hopfCoordMetric g p) Γ (extChartAt HopfI p).target →
      ∃ u v : HopfV, LinearIndependent ℝ ![u, v] ∧
        hopfCoordMetric g p (extChartAt HopfI p p)
          (hopfCoordCurv Γ (extChartAt HopfI p p) u v u) v ≥ 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches the Lean `Result`. Both say: for every smooth metric there is a point p such that, for every smooth Levi-Civita Γ on the chart at p, some linearly independent pair (u, v) has g(R(u,v)u, v) ≥ 0. The English paraphrase also states the order of quantifiers correctly. Γ is fixed uniquely by the Koszul condition, because G is nondegenerate, so "for every Γ" adds nothing beyond the one Levi-Civita connection.
- **From the wild part: no, it is only a restatement.** The only extra facts are that R(u,v) = −R(v,u) and that linear independence is unchanged when you swap u and v. Swapping the two vectors turns ⟨R(u,v)v, u⟩ into −⟨R(u,v)u, v⟩. So `Result` is just the negation of positive sectional curvature with a flipped sign, and the submission's own `reverse` theorem proves the two are equivalent. The hypothesis is used whole, and the derivation is a change of notation. This adds no mathematical content, so it's not worth keeping.
- **Novelty.** Sectional curvature can be written as ⟨R(u,v)v, u⟩ or as −⟨R(u,v)u, v⟩, and that this is a pure sign convention is textbook material. The Hopf question for S²×S² is classical ([Wikipedia](https://www.Wikipedia.org/wiki/Hopf_conjecture), [MathWorld](https://mathworld.wolfram.com/HopfConjecture.html)).
- **Side note on the hypothesis itself.** The search turned up a recent arXiv preprint ([2612.15031](https://arxiv.org/pdf/2612.15031)). A search summary says it claims a metric of positive sectional curvature on S²×S², and attributes a reported Brendle–Hung (2026) announcement to MathWorld. I opened neither page, so all of this is second-hand. If the claim holds, the hypothesis is false, which makes this result even less worth keeping.
- **Search run:** "Hopf conjecture S2 x S2 positive sectional curvature sign convention R(u,v)u,v". Other results: [Bettiol thesis](https://www.lehman.cuny.edu/faculty/rbettiol/files/Bettiol-Thesis.pdf), [arXiv 1210.0043](https://arxiv.org/pdf/1210.0043), [Kennard et al., Compositio](https://cambridge.org/core/services/aop-cambridge-core/content/view/C4AE46FE0B726A8C0DADC5BB7407DF52/S0010437X16008150a.pdf/on-a-generalized-conjecture-of-hopf-with-symmetry.pdf), [Knill discrete Hopf](https://legacy-www.math.harvard.edu/~knill/graphgeometry/papers/discretehopf.pdf).
