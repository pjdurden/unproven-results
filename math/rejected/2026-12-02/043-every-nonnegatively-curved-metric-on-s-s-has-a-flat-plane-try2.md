# Every nonnegatively curved metric on S² × S² has a flat plane

- Hypothesis: #43 S2 x S2 has no positive curvature ([file](../../hypotheses/043-s2-x-s2-has-no-positive-curvature.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [043-every-nonnegatively-curved-metric-on-s-s-has-a-flat-plane-try2.lean](043-every-nonnegatively-curved-metric-on-s-s-has-a-flat-plane-try2.lean)

## Result
Take any smooth Riemannian metric on S² × S² together with its Levi-Civita connection, written in Mathlib's charts. If every sectional curvature of this metric is nonnegative at every point, then the metric has a flat plane somewhere. That is, there is a point p and two linearly independent tangent vectors u, v at p with ⟨R(u,v)v, u⟩ = 0.

This is the pointwise version of an open problem about nonnegatively curved metrics on S² × S²: must zero curvature appear somewhere? The round product metric shows that zero curvature does occur, since its mixed planes are flat. The Result says that zero curvature can never be removed while curvature stays nonnegative. In particular, no deformation of the product metric through nonnegatively curved metrics can reach a metric that has no flat planes.

## How it follows from the hypothesis
1. Fix a smooth metric g and a smooth Levi-Civita atlas Γ for it. Assume every sectional pairing ⟨R(u,v)v,u⟩ at the chart centres is nonnegative.
2. Suppose, for contradiction, that g has no flat plane: for every point p and every independent pair u, v, the pairing is not 0.
3. At each point p, the pairing is nonnegative (step 1) and not zero (step 2), so it is strictly positive.
4. So at each p, the field Γ p is a smooth Christoffel field on the chart target, and it makes every independent pair strictly positively curved at the chart centre. This is exactly `HopfPositiveSectional g`.
5. Together with `HopfIsSmoothMetric g`, this is a positively curved metric on S² × S², which the Hypothesis rules out. So a flat plane exists.
6. (Converse) Given a positively curved metric, the axiom of choice picks a Christoffel field at every point, which gives a Levi-Civita atlas. Its curvature is nonnegative, so the Result supplies a flat plane. But that plane's curvature is also strictly positive, which is a contradiction. So the Result also implies the Hypothesis.

## Why the hypothesis is needed
Without the Hypothesis, nothing stops a nonnegatively curved metric from having strictly positive curvature on every plane. Mathlib has no curvature comparison, no Synge or Bonnet–Myers type argument, and no topological invariant that could exclude such a metric. The `reverse` theorem shows that the Result is exactly as strong as the Hypothesis: any outright proof of the Result would also prove the Hopf conjecture for S² × S².

A caution on status: a recent preprint, reported as arXiv:2608.19068, claims to construct a metric of positive sectional curvature on S² × S². I have not checked that claim. If it is correct, the Hypothesis is false. Because of the `reverse` theorem, the Result would then be false too.

```lean
/-- `Γ p` is a smooth Levi-Civita connection (Christoffel symbols) for `g` in the chart at
every point `p`. -/
def HopfLeviCivitaAtlas (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ)
    (Γ : HopfM → HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV) : Prop :=
  ∀ p : HopfM, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Γ p) (extChartAt HopfI p).target ∧
    HopfIsChristoffel (hopfCoordMetric g p) (Γ p) (extChartAt HopfI p).target

/-- All sectional curvatures are nonnegative at every point. -/
def HopfNonnegSectional (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ)
    (Γ : HopfM → HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV) : Prop :=
  ∀ p : HopfM, ∀ u v : HopfV, LinearIndependent ℝ ![u, v] →
    0 ≤ hopfCoordMetric g p (extChartAt HopfI p p)
          (hopfCoordCurv (Γ p) (extChartAt HopfI p p) u v v) u

/-- Every smooth nonnegatively curved metric on `S² × S²` has a flat plane somewhere. -/
def Result : Prop :=
  ∀ (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ)
    (Γ : HopfM → HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV),
    HopfIsSmoothMetric g → HopfLeviCivitaAtlas g Γ → HopfNonnegSectional g Γ →
    ∃ p : HopfM, ∃ u v : HopfV, LinearIndependent ℝ ![u, v] ∧
      hopfCoordMetric g p (extChartAt HopfI p p)
        (hopfCoordCurv (Γ p) (extChartAt HopfI p p) u v v) u = 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** The English matches the Result. The Result says every smooth metric on S²×S² with a Levi-Civita atlas and nonnegative sectional pairings at the chart centres has a point p and an independent pair u, v with ⟨R(u,v)v,u⟩ = 0. The curvature definition uses the right sign: K = ⟨R(u,v)v,u⟩, with R(u,v) = ∇_u∇_v − ∇_v∇_u on coordinate fields. The Koszul formula is also correct. The extra remark that no nonnegatively curved deformation can reach a metric with no flat planes follows directly from the Result. One framing problem: the English calls this "the pointwise version of an open problem." That open problem is just the Hypothesis written in contrapositive form, not a separate question.

**From the wild part.** No. The Result is the Hypothesis restated. Nonnegative curvature plus "no flat plane" gives strictly positive curvature, which is exactly `HopfPositiveSectional`. The write-up's own step 6 proves the converse: the Result implies the Hypothesis, with choice used only to pick the Γ fields. So the "Result" is the Hopf conjecture for S²×S² with ¬∃ turned into ∀…∃ and the nonnegativity condition carried along. Nothing new is derived from the wild part. It is the wild part, in different words.

**Novelty and status.** The statement is the classical Hopf conjecture for S²×S², so it is known. It is also now very likely false. arXiv:2608.19068, by S. Brendle and P.K. Hung, "A metric on S²×S² with positive sectional curvature," dated 19 Aug 2026, constructs such a metric. Their method is a Cheeger deformation of the product metric, giving the nonnegatively curved Cheeger–Müter metric, followed by a third-order perturbation. Some of the calculations were done in Mathematica. Later papers already cite it: 2608.20888, 2608.22133 (S²×S³) and 2609.11980 (S³×S³). If the construction holds, both the Hypothesis and this Result are false. The write-up's mention of the preprint is accurate, but the authors only listed it as a caveat.

**Verdict:** don't keep it. It is a disguised restatement of a conjecture that is likely refuted.

Sources:
- https://arxiv.org/abs/2608.19068
- https://arxiv.org/pdf/2608.20888
- https://arxiv.org/pdf/2608.22133
- https://arxiv.org/pdf/2609.11980
- https://mathworld.wolfram.com/HopfConjecture.html
- https://en.wikipedia.org/wiki/Hopf_conjectures
