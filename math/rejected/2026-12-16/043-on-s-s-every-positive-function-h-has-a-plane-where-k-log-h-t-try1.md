# On S² × S², every positive function h has a plane where K ≤ |∇ log h|² − (tr Hess h)/h

- Hypothesis: #43 S2 x S2 has no positive curvature ([file](../../hypotheses/043-s2-x-s2-has-no-positive-curvature.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-16
- Status: REJECTED
- Lean: [043-on-s-s-every-positive-function-h-has-a-plane-where-k-log-h-t-try1.lean](043-on-s-s-every-positive-function-h-has-a-plane-where-k-log-h-t-try1.lean)

## Result

Let g be any smooth Riemannian metric on S² × S² and let h be any smooth positive function on it. Then there is a point p and a tangent plane P at p whose sectional curvature satisfies

K(P) ≤ |∇h|² / h² − (Hess h(e₁,e₁) + Hess h(e₂,e₂)) / h,

where e₁, e₂ is an orthonormal basis of P.

So no function h can serve as a certificate that the curvature lies strictly above this second-order expression on every plane. The function is arbitrary and has no prior relation to the metric.

The Lean statement clears denominators and uses a linearly independent pair u, v instead of an orthonormal one:

h² ⟨R(u,v)v,u⟩ + h ( |v|² Hess h(u,u) + |u|² Hess h(v,v) − 2⟨u,v⟩ Hess h(u,v) ) ≤ |∇h|² ( |u|²|v|² − ⟨u,v⟩² ).

The Christoffel symbols Γ and the gradient field N enter as given data, pinned down by the Koszul formula and by ⟨N, z⟩ = dh(z). Their existence for a smooth metric is standard, but it is not proved in the Lean file.

## How it follows from the hypothesis

1. Suppose the inequality fails for some g and h. Then the reverse strict inequality holds at every point and for every independent pair.
2. Form the new metric g' = h⁻² g. It is symmetric, positive definite and smooth in every chart (`hopfCoordMetric_conf`, `conf_smooth`).
3. Define Γ'(a,b) = Γ(a,b) + h⁻¹ ( g(a,b) N − dh(a) b − dh(b) a ). It is smooth (`cGam_smooth`). Differentiating h⁻² g entry by entry (`dGconf`) shows that Γ' satisfies the Koszul formula for g' (`cGam_christ`).
4. Differentiate Γ' (`dGam`). Differentiating the symmetry of g and the identity g(N,z) = dh(z) gives the other first-order relations needed (`dG_symm`, `dN_rel`).
5. Substitute into the curvature formula. Metric compatibility and the symmetry of Γ cancel every first-order term that is not tensorial (`alg`, `conf_curv`). What remains is
   g(R'(u,v)v,u) = g(R(u,v)v,u) + h⁻¹ ( |v|² Hess h(u,u) + |u|² Hess h(v,v) − 2⟨u,v⟩ Hess h(u,v) ) − h⁻² |∇h|² ( |u|²|v|² − ⟨u,v⟩² ).
6. By step 1 the right side is positive for every independent pair (`num`). Hence g' is a smooth metric of positive sectional curvature on S² × S², which contradicts the hypothesis.

## Why the hypothesis is needed

The argument turns a failing pair (g, h) into a positively curved metric on S² × S², and only the Hopf claim rules such a metric out. The theorem `reverse` confirms this: taking h = 1 and N = 0 recovers the Hopf claim from Result. An outright proof of Result would therefore settle the Hopf conjecture for S² × S². The forward direction carries the extra content, since it handles an arbitrary function h through the full conformal curvature computation.

```lean
/-- A function on `S² × S²` written in the chart at `p`. -/
def hopfCoordFun (h : HopfM → ℝ) (p : HopfM) (y : HopfV) : ℝ :=
  h ((extChartAt HopfI p).symm y)

/-- `h` is a smooth, everywhere positive function on `S² × S²`. -/
def HopfIsSmoothPositive (h : HopfM → ℝ) : Prop :=
  (∀ x, 0 < h x) ∧
  ∀ p : HopfM, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (hopfCoordFun h p)
    (extChartAt HopfI p).target

/-- `Γ p` is the smooth field of Levi-Civita Christoffel symbols of `g` in the chart at `p`. -/
def HopfIsLeviCivita (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ)
    (Γ : HopfM → HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV) : Prop :=
  ∀ p : HopfM,
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Γ p) (extChartAt HopfI p).target ∧
    HopfIsChristoffel (hopfCoordMetric g p) (Γ p) (extChartAt HopfI p).target

/-- `N p` is the smooth gradient field of `h` for `g` in the chart at `p`. -/
def HopfIsGradient (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (h : HopfM → ℝ)
    (N : HopfM → HopfV → HopfV) : Prop :=
  ∀ p : HopfM,
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (N p) (extChartAt HopfI p).target ∧
    ∀ y ∈ (extChartAt HopfI p).target, ∀ z : HopfV,
      hopfCoordMetric g p y (N p y) z = fderiv ℝ (hopfCoordFun h p) y z

/-- The inner product on the tangent space at `p`. -/
def hopfInner (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (p : HopfM) (u v : HopfV) : ℝ :=
  hopfCoordMetric g p (extChartAt HopfI p p) u v

/-- The curvature term `⟨R(u,v)v, u⟩` at `p`. -/
def hopfRm (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ)
    (Γ : HopfM → HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV) (p : HopfM) (u v : HopfV) : ℝ :=
  hopfCoordMetric g p (extChartAt HopfI p p)
    (hopfCoordCurv (Γ p) (extChartAt HopfI p p) u v v) u

/-- The Riemannian Hessian of `h` at `p`. -/
def hopfHess (h : HopfM → ℝ)
    (Γ : HopfM → HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV) (p : HopfM) (u v : HopfV) : ℝ :=
  fderiv ℝ (fderiv ℝ (hopfCoordFun h p)) (extChartAt HopfI p p) u v
    - fderiv ℝ (hopfCoordFun h p) (extChartAt HopfI p p) (Γ p (extChartAt HopfI p p) u v)

/-- The squared length of the gradient at `p`. -/
def hopfGradSq (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ)
    (N : HopfM → HopfV → HopfV) (p : HopfM) : ℝ :=
  hopfCoordMetric g p (extChartAt HopfI p p) (N p (extChartAt HopfI p p))
    (N p (extChartAt HopfI p p))

/-- For every smooth metric and every smooth positive function `h` on `S² × S²`, some tangent
plane has sectional curvature at most `|∇h|²/h² - (trace of Hess h on the plane)/h`
(written here without denominators, for a basis `u, v` of the plane). -/
def Result : Prop :=
  ∀ (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (h : HopfM → ℝ),
    HopfIsSmoothMetric g → HopfIsSmoothPositive h →
    ∀ (Γ : HopfM → HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV) (N : HopfM → HopfV → HopfV),
      HopfIsLeviCivita g Γ → HopfIsGradient g h N →
      ∃ (p : HopfM) (u v : HopfV), LinearIndependent ℝ ![u, v] ∧
        (h p) ^ 2 * hopfRm g Γ p u v
          + h p * (hopfInner g p v v * hopfHess h Γ p u u
              + hopfInner g p u u * hopfHess h Γ p v v
              - 2 * hopfInner g p u v * hopfHess h Γ p u v)
        ≤ hopfGradSq g N p *
            (hopfInner g p u u * hopfInner g p v v - (hopfInner g p u v) ^ 2)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN

NOTES:

**Bottom line: do not keep.** Result is the Hopf conjecture in conformal coordinates, and 2026 preprints report that the conjecture is false. If they are right, Result is false too.

**MATCH**
- The Lean inequality is the English one with denominators cleared, for a linearly independent pair instead of an orthonormal basis. The signs and the conformal formula agree with my hand check.
- Γ and N are supplied as data. The English discloses this, and their existence is standard.
- The text should say "conditional on Hopf" in the headline, which currently reads as an unconditional theorem.
- The "extra content" remark is overstated, for the reason below.

**FROM_WILD**
- The inequality fails for (g, h) at every plane exactly when h⁻²g has positive sectional curvature. So Result says "no metric of the form h⁻²g is positively curved".
- Every metric has that form (take h = 1), so the pairs (g, h) give exactly the set of all metrics. Result is therefore equivalent to the hypothesis, as the submission's own `reverse` theorem shows.
- The arbitrary h adds no strength. The only extra ingredient is the textbook formula for curvature under a conformal change.
- Result does depend on the Hopf claim, but only as a restatement, which your criteria count as NO.

**The hypothesis appears to be false**
- "Status: open" is out of date. Brendle and Hung, "A metric on S² × S² with positive sectional curvature" (v1 19 Aug 2026, v2 24 Aug 2026), construct such a metric by a third-order perturbation of a Cheeger-deformed metric. The arXiv page shows no withdrawal: https://arxiv.org/abs/2608.19068
- Fang and Wu (9 Dec 2026) give a second-variation proof and an explicit metric: https://arxiv.org/abs/2612.15031
- Search results list further papers that build on this or rework it. I saw only search summaries of these: https://arxiv.org/abs/2612.00394 and https://arxiv.org/abs/2612.08424
- If any of these metrics is correct, taking it with h = 1 violates Result. The Lean implication stays valid but is vacuous.
- I did not check these proofs, and I found no journal publication. Per the search summary, MathWorld still says "if verified": https://mathworld.wolfram.com/HopfConjecture.html
- The cited Wikipedia page still presents the question as open and does not mention the 2026 work: https://en.wikipedia.org/wiki/Hopf_conjectures

**NOVELTY**
- I did not find this exact inequality in print. I mark it KNOWN because its content is the Hopf question plus a standard formula.
- Closest related work: a 2022 *Journal of Mathematics* paper claims the Hopf conjecture for metrics conformal to the product metric or to doubly warped products. I saw only the search summary, because the page returned a 403: https://doaj.org/article/20a0f2cb2d804c5b83010575cb34eaaa
- Kennard and Wylie study a related "sec + Hess f + df²" condition: https://arxiv.org/abs/1410.1558

**Searches run**
- Hopf conjecture on S²×S² with conformal change and Hessian
- Metrics conformal to the product metric on S²×S²
- Weighted sectional curvature (Kennard–Wylie)
- Brendle–Hung 2026 and its verification
