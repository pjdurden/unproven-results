# Nonnegatively curved metrics on S² × S² have a flat plane

- Hypothesis: #43 S2 x S2 has no positive curvature ([file](../../hypotheses/043-s2-x-s2-has-no-positive-curvature.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [043-nonnegatively-curved-metrics-on-s-s-have-a-flat-plane-try2.lean](043-nonnegatively-curved-metrics-on-s-s-have-a-flat-plane-try2.lean)

## Result
Take any smooth Riemannian metric on S² × S² whose sectional curvature is nonnegative everywhere, with a smooth Levi-Civita Christoffel field picked at each point. Then at some point there is a 2-plane, spanned by linearly independent u, v, whose curvature numerator ⟨R(u,v)v,u⟩ is exactly zero.

## How it follows from the hypothesis
1. Suppose g is smooth, Γ_p is a Christoffel field at each p, and ⟨R(u,v)v,u⟩ ≥ 0 for every independent pair u, v.
2. Suppose, for contradiction, that no point has an independent pair with ⟨R(u,v)v,u⟩ = 0.
3. Then at every point and for every independent pair, the numerator is both ≥ 0 and ≠ 0, so it is > 0.
4. So g, with the fields Γ_p, has positive sectional curvature. The Hypothesis forbids this.

## Why the hypothesis is needed
Without the Hypothesis, a positively curved metric would contradict the Result: every 2-plane would have positive curvature, so none would be flat. The `reverse` theorem proves that the Result implies the Hypothesis. The two statements are therefore equivalent, and the Result is a reformulation (the "flat plane" form of the Hopf statement), not a new consequence. If the reported counterexample is correct, it contradicts the Result too.

```lean
open Metric

/-- Curvature numerator `⟨R(u,v)v,u⟩` at the center of the chart at `p`, for the field `Γ`. -/
def hopfNum (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (p : HopfM)
    (Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV) (u v : HopfV) : ℝ :=
  hopfCoordMetric g p (extChartAt HopfI p p)
    (hopfCoordCurv Γ (extChartAt HopfI p p) u v v) u

/-- Every smooth metric on `S² × S²` that is nonnegatively curved (for a chosen smooth
Levi-Civita field at each point) has a point with a flat 2-plane. -/
def Result : Prop :=
  ∀ g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ, HopfIsSmoothMetric g →
    ∀ Γf : HopfM → HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV,
      (∀ p, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Γf p) (extChartAt HopfI p).target ∧
        HopfIsChristoffel (hopfCoordMetric g p) (Γf p) (extChartAt HopfI p).target ∧
        ∀ u v : HopfV, LinearIndependent ℝ ![u, v] → 0 ≤ hopfNum g p (Γf p) u v) →
      ∃ p : HopfM, ∃ u v : HopfV, LinearIndependent ℝ ![u, v] ∧ hopfNum g p (Γf p) u v = 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: This is not worth keeping. Result is the Hypothesis rewritten as its contrapositive, so nothing new is gained.

- **Match:** The English claim fits the Lean Result. Both say that a smooth metric with ⟨R(u,v)v,u⟩ ≥ 0, for a chosen smooth Christoffel field at each point, has some point with an independent pair u, v where the numerator is exactly 0. The Lean checks this only at the centre of each chart, so it is a pointwise statement, and the English matches that. The sign convention (R(u,v)w = ∇_u∇_v w − ∇_v∇_u w, paired as ⟨R(u,v)v,u⟩) is the standard one, so this numerator is positive on round spheres.
- **From wild:** The proof only uses that "≥ 0 and never = 0" means "> 0". The submission's own `reverse` theorem proves Result → Hypothesis, so the two are logically equivalent. That makes Result a restatement, not a consequence that rests on the wild part. NO.
- **Novelty:** "Every nonnegatively curved metric on S²×S² has somewhere a plane of zero curvature" is the textbook way the Hopf conjecture is usually stated (Wikipedia; Bär 2012; Burago's flat-torus paper). So the statement is known: it is the conjecture itself.
- **Possible status change:** One 2026 arXiv paper cites "Brendle–Hung [BH26]" as having disproved the positive-curvature version. I found this only as a secondary citation and could not find the Brendle–Hung paper itself. If it holds, the Hypothesis is false and the Result is false along with it, which the submission's own notes already concede. That is one more reason to discard it.

Searches: "Hopf conjecture S2 x S2 nonnegative curvature metric must have a flat plane equivalent"

Sources:
- [Hopf conjecture (Wikipedia)](https://www.Wikipedia.org/wiki/Hopf_conjecture)
- [Geometrically formal 4-manifolds with nonnegative sectional curvature (Bär)](https://arxiv.org/pdf/1212.1325)
- [An isolated totally geodesic flat torus in nonnegative curvature](https://arxiv.org/pdf/2611.39260)
- [PL-manifold of nonnegative curvature homeomorphic to S²×S² is a metric product](https://www.ams.org/proc/2011-139-12/S0002-9939-2011-10861-X/)
- [A Metric with Positive Sectional Curvature on S³×S³](https://arxiv.org/pdf/2609.11980)
- [Flag Foliations Functionals. The Hopf Hypothesis](https://arxiv.org/pdf/0905.0818)
