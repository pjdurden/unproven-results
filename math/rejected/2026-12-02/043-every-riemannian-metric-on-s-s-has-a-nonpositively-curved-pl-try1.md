# Every Riemannian metric on S² × S² has a nonpositively curved plane spanned by two unit vectors

- Hypothesis: #43 S2 x S2 has no positive curvature ([file](../../hypotheses/043-s2-x-s2-has-no-positive-curvature.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [043-every-riemannian-metric-on-s-s-has-a-nonpositively-curved-pl-try1.lean](043-every-riemannian-metric-on-s-s-has-a-nonpositively-curved-pl-try1.lean)

## Result
Take any smooth Riemannian metric g on S² × S², and in every chart take a smooth choice Γ of Levi-Civita Christoffel symbols. Then there is a point p and two linearly independent tangent vectors u, v at p with these properties:
- both vectors have length 1 for g;
- the curvature pairing satisfies ⟨R(u,v)v, u⟩ ≤ 0.

In words, every metric on S² × S² has somewhere a nonpositively curved 2-plane, and that plane can be given by two g-unit vectors.

## How it follows from the hypothesis
1. Suppose the Result fails for some g and some smooth Levi-Civita field Γ. Then the following holds at every point p, in the chart at p. If u and v are linearly independent and ⟨R(u,v)v,u⟩ ≤ 0, then (u, v) cannot be rescaled into a pair of g-unit vectors that still has ⟨R(u,v)v,u⟩ ≤ 0.
2. At the center y₀ of the chart at p, the coordinate metric is g at p itself. The chart point maps back to p (`extChartAt_to_inv`). The transition map `chart ∘ chart⁻¹` is the identity near y₀, because the target is a neighbourhood when there is no boundary. So its derivative is the identity (`chart_comp_symm_fderiv`, `coordMetric_center`). It follows that the coordinate metric at y₀ is positive definite.
3. Linear independence gives u ≠ 0 and v ≠ 0. So G(u,u) > 0 and G(v,v) > 0. Set a = G(u,u)^(-1/2) and b = G(v,v)^(-1/2). Then a·u and b·v are unit vectors, and they are still linearly independent.
4. The coordinate curvature is linear in its first slot and quadratic in the repeated slot (`curv_smul_left`, `curv_smul_right`). Therefore ⟨R(au,bv)bv, au⟩ = a²b²·⟨R(u,v)v,u⟩, and the sign is unchanged (`normalize_aux`).
5. Steps 2 to 4 together show that every linearly independent pair (u, v) has ⟨R(u,v)v,u⟩ > 0 at every chart center. With the given smooth Γ, this means g has positive sectional curvature. Since g is also a smooth metric, this contradicts the Hypothesis.

## Why the hypothesis is needed
The Result says that no smooth metric on S² × S² can have positive curvature on every plane at every point. That is the Hopf conjecture itself, which is open. The `reverse` theorem proves that the Result implies the Hypothesis. It takes the Christoffel fields that positive curvature supplies and joins them into one atlas, and the Result then gives a plane that contradicts positivity. So the two statements are equivalent, and the Result cannot be proved without settling the open problem.

```lean
/-- `Γ p` is a smooth Levi-Civita connection (Christoffel symbols) for `g` in the chart at
every point `p`. -/
def HopfLeviCivitaAtlas (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ)
    (Γ : HopfM → HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV) : Prop :=
  ∀ p : HopfM, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Γ p) (extChartAt HopfI p).target ∧
    HopfIsChristoffel (hopfCoordMetric g p) (Γ p) (extChartAt HopfI p).target

/-- Every smooth Riemannian metric on `S² × S²` (with its Levi-Civita connection) has a point
and two `g`-unit, linearly independent tangent vectors spanning a plane of nonpositive
curvature. -/
def Result : Prop :=
  ∀ (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ)
    (Γ : HopfM → HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV),
    HopfIsSmoothMetric g → HopfLeviCivitaAtlas g Γ →
    ∃ p : HopfM, ∃ u v : HopfV, LinearIndependent ℝ ![u, v] ∧
      hopfCoordMetric g p (extChartAt HopfI p p) u u = 1 ∧
      hopfCoordMetric g p (extChartAt HopfI p p) v v = 1 ∧
      hopfCoordMetric g p (extChartAt HopfI p p)
        (hopfCoordCurv (Γ p) (extChartAt HopfI p p) u v v) u ≤ 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says what `Result` says. Both quantify over every smooth metric g and every smooth Levi-Civita Christoffel field Γ, and conclude that some point has a g-unit, linearly independent pair (u, v) with ⟨R(u,v)v,u⟩ ≤ 0, measured at the chart centre. The English adds nothing.
- **From wild.** It does not come from the wild part. `Result` is just the Hypothesis again, plus one trivial step: scaling u and v by a and b multiplies the curvature pairing by a²b², which is positive, so the vectors can be made unit length without changing the sign. The write-up says itself that the two statements are equivalent (its "reverse" theorem). So this is a restatement, not a consequence. Nothing new is learned beyond the open problem.
- **Novelty.** The Hopf product conjecture for S²×S² is a classic open problem (Hopf, 1931), and restating it with normalised vectors is folklore.
- **The hypothesis has apparently been disproved, which matters more.** Brendle and Hung posted arXiv:2608.19068, "A metric on S²×S² with positive sectional curvature" (19 Aug 2026, v2 24 Aug 2026). It claims a positively curved metric built from a Cheeger deformation followed by a third-order perturbation. Several follow-up papers (2608.20888, 2612.00352, 2612.00394) already use it as settled. I only read abstracts and excerpts, not the proof. If it holds up, the Hypothesis is false and `Result` is false too, so a conditional theorem built on it is worthless. Either way: discard.
- **Searches:** "Hopf conjecture S2 x S2 positive sectional curvature open problem" and "Brendle Hung positive sectional curvature S^2 x S^2 arXiv 2026". Sources:
  - [Wikipedia: Hopf conjecture](https://en.wikipedia.org/wiki/Hopf_conjecture)
  - [MathWorld: Hopf Conjecture](https://mathworld.wolfram.com/HopfConjecture.html)
  - [arXiv:2608.19068](https://arxiv.org/abs/2608.19068)
  - [arXiv:2608.20888](https://arxiv.org/pdf/2608.20888)
  - [arXiv:2612.00352](https://arxiv.org/abs/2612.00352)
  - [arXiv:2612.00394](https://arxiv.org/pdf/2612.00394)
  - [arXiv:1210.0043](https://arxiv.org/pdf/1210.0043)
