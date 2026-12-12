# A count excess and an opposite deficit relative to the CMB-predicted quasar dipole

- Hypothesis: #59 The cosmological principle is false ([file](../../hypotheses/059-the-cosmological-principle-is-false.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [059-a-count-excess-and-an-opposite-deficit-relative-to-the-cmb-p-try1.lean](059-a-count-excess-and-an-opposite-deficit-relative-to-the-cmb-p-try1.lean)

## Result
Use the CMB temperature dipole to predict the source counts kinematically: `predicted(n) = nbar (1 + (2 + x(1+α)) (T(n)/T0 - 1))`. Then there is a sky direction `n` where the observed counts are strictly higher than this prediction, and in the opposite direction `-n` they are strictly lower. So the counts that remain after the CMB-based correction have a real axis on the sky, with one end over-dense and the other under-dense.

## How it follows from the hypothesis
1. **Residual formula (`key`).** Substitute the kinematic CMB law into the prediction. The factor `T0` cancels, and then the Ellis–Baldwin law gives `counts(n) - predicted(n) = nbar K <vMat - vCMB, n> / c`, with `K = 2 + x(1+α)`.
2. The hypothesis says `d = vMat - vCMB` is not zero, so `‖d‖ > 0`.
3. The vector `u = d/‖d‖` has norm 1, so it is a point of the celestial sphere.
4. `<d, u> = ‖d‖⁻¹ ‖d‖² = ‖d‖ > 0`. Also `K > 0` because `x, α > 0`, and `nbar, c > 0`. So by step 1 the residual at `u` is strictly positive, which is an excess.
5. For the antipode `-u`, `<d, -u> = -‖d‖ < 0`, so the residual there is strictly negative, which is a deficit.

## Why the hypothesis is needed
If `vMat = vCMB`, the residual in step 1 is `nbar K <0, n>/c = 0` in every direction. The counts then match the CMB-based prediction exactly, so no direction can show an excess (`noResult`). `notAlways` supplies such a world, which proves `needs`. The converse holds too: whenever the Result holds, the two frames differ (`reverse`).

```lean
/-- Source counts predicted from the CMB dipole under the purely kinematic interpretation. -/
def predicted (w : World) (n : S2) : ℝ :=
  w.nbar * (1 + (2 + w.x * (1 + w.alpha)) * (w.cmbTemp n / w.T0 - 1))

/-- The opposite direction on the celestial sphere. -/
def antipode (n : S2) : S2 :=
  ⟨-(n : EuclideanSpace ℝ (Fin 3)), by
    rw [mem_sphere_zero_iff_norm, norm_neg]
    exact mem_sphere_zero_iff_norm.mp n.2⟩

/-- There is an axis with a strict count excess over the CMB-based prediction at one end
and a strict deficit at the other. -/
def Result (w : World) : Prop :=
  ∃ n : S2, w.counts n > predicted w n ∧ w.counts (antipode n) < predicted w (antipode n)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Not worth keeping. The Result is a restatement of the hypothesis inside the model, and the result itself is already known.

- **Match:** The English matches Result. Result says there is a direction `n` where the counts are strictly above the CMB-based kinematic prediction and the opposite direction `-n` where they are strictly below. The English says that, plus the derivation. "Real axis" is commentary, not an extra claim.
- **Why FROM_WILD is NO:** The model builds in both laws. The counts follow Ellis–Baldwin with `vMat`, and the CMB temperature follows the kinematic law with `vCMB`. Substituting one into the other gives the residual: counts(n) − predicted(n) = nbar·K·⟨vMat − vCMB, n⟩/c, with K > 0. That is an affine function on the sphere. It has an antipodal sign change exactly when vMat − vCMB ≠ 0, which is the Hypothesis itself. The submission proves the converse (`reverse`), so Result ⇔ Hypothesis. The physics is all in the modelling assumptions. What remains is linear algebra: a nonzero linear functional is positive at d/‖d‖ and negative at −d/‖d‖. None of the hard questions are touched: the size of the excess, its statistical significance, systematics, source evolution, or whether the dipole means a frame mismatch rather than intrinsic anisotropy.
- **Novelty:** The idea is the Ellis–Baldwin (1984) test itself. If the matter and CMB rest frames coincide, the count dipole must equal [2 + x(1+α)]v/c along the CMB dipole. Any mismatch leaves a residual dipole. Secrest et al. (2021) measured exactly this residual, and many papers have since tested it. One search ("Ellis Baldwin test quasar dipole excess over CMB kinematic expectation") found it at once:
  - [The Ellis–Baldwin test (review)](https://www.ncbi.nlm.nih.gov/pmc/articles/PMC11821290/)
  - [Testing the cosmological principle with quasars](https://arxiv.org/pdf/2606.00551)
  - [The CatWISE2020 quasar dipole: a reassessment](https://arxiv.org/pdf/2511.00822)
  - [The expected kinematic matter dipole is robust against source evolution](https://arxiv.org/pdf/2404.07929)
  - [arXiv:2602.05700](https://arxiv.org/pdf/2602.05700)
