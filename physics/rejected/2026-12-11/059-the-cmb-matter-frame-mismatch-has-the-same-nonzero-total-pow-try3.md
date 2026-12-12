# The CMB/matter frame mismatch has the same nonzero total power along every orthogonal triad of sky directions

- Hypothesis: #59 The cosmological principle is false ([file](../../hypotheses/059-the-cosmological-principle-is-false.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [059-the-cmb-matter-frame-mismatch-has-the-same-nonzero-total-pow-try3.lean](059-the-cmb-matter-frame-mismatch-has-the-same-nonzero-total-pow-try3.lean)

## Result
Each sky gives a velocity-equivalent anisotropy in a direction n. For the CMB it is β_CMB(n) = T(n)/T0 − 1. For the counts it is β_mat(n) = (N(n)/n̄ − 1)/(2 + x(1+α)). Their difference is the gap g(n) = β_mat(n) − β_CMB(n).

`Result` says there is one number D > 0 with the following property: for every orthonormal triad of directions (e1, e2, e3), g(e1)² + g(e2)² + g(e3)² = D. So two things hold at once:
- D does not depend on how an observer orients three mutually orthogonal telescopes.
- No orientation makes the gap vanish on all three axes.

The proof shows D = ‖vMat − vCMB‖²/c². `Result` itself only says that some positive D exists.

## How it follows from the hypothesis
1. (`gap_eq`) Substitute the kinematic CMB law and the Ellis–Baldwin law. The factors T0, n̄ and the coefficient 2 + x(1+α) > 0 cancel, leaving g(n) = ⟨vMat − vCMB, n⟩/c. So the gap is a linear functional on the sky with vector Δ = vMat − vCMB.
2. (`gap_sq_axis`) For each vector b_i of an orthonormal basis, g(b_i)² = ⟨Δ,b_i⟩⟨Δ,b_i⟩/c².
3. (`sum_sq_inner`) Parseval for an orthonormal basis (`OrthonormalBasis.sum_inner_mul_inner`), together with symmetry of the real inner product, gives Σ_i ⟨Δ,b_i⟩² = ⟨Δ,Δ⟩ = ‖Δ‖². This holds for every basis b.
4. (`main`) Adding up gives Σ_i g(b_i)² = ‖Δ‖²/c², the same for every triad. The hypothesis vMat ≠ vCMB means Δ ≠ 0, so ‖Δ‖ > 0. Then D = ‖Δ‖²/c² > 0.

## Why the hypothesis is needed
If the two frames coincide (vMat = vCMB), step 1 makes the gap zero in every direction. Every triad sum is then 0, so no positive D exists. `needs` checks this in the world `mkWorld 0 0` using the standard basis. Steps 2 to 4 only produce a positive invariant because the hypothesis supplies Δ ≠ 0.

```lean
/-- A direction of an orthonormal triad, as a point of the celestial sphere. -/
def axis (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (i : Fin 3) : S2 :=
  ⟨b i, mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 i)⟩

/-- Velocity-equivalent CMB anisotropy read off the temperature map. -/
def betaCMB (w : World) (n : S2) : ℝ := w.cmbTemp n / w.T0 - 1

/-- Velocity-equivalent count anisotropy read off the source counts. -/
def betaMat (w : World) (n : S2) : ℝ :=
  (w.counts n / w.nbar - 1) / (2 + w.x * (1 + w.alpha))

/-- Discrepancy between the two skies in direction `n`. -/
def gap (w : World) (n : S2) : ℝ := betaMat w n - betaCMB w n

/-- Every orthonormal triad of sky directions sees the same total squared discrepancy,
and that total is strictly positive. -/
def Result (w : World) : Prop :=
  ∃ D : ℝ, 0 < D ∧
    ∀ b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
      ∑ i, (gap w (axis b i)) ^ 2 = D
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English says there is one D > 0 that equals g(e1)² + g(e2)² + g(e3)² for every orthonormal triad. That is exactly what `Result` says. The line "no orientation makes the gap vanish on all three axes" follows directly from D > 0. The formula D = ‖vMat − vCMB‖²/c² is labelled as coming from the proof, not as part of `Result`, so the English doesn't overclaim.
- **FROM_WILD:** No. The result is a restatement of the hypothesis plus textbook maths. The modelling axioms (`cmb_kinematic`, `counts_ellisBaldwin`) make both skies pure dipoles, so the gap is just ⟨Δ, n⟩/c with Δ = vMat − vCMB. Parseval then gives Σᵢ⟨Δ, bᵢ⟩² = ‖Δ‖² for any orthonormal basis; that is just the rotational invariance of a vector's length. The hypothesis is only used to get Δ ≠ 0, hence ‖Δ‖² > 0. So `Result` amounts to "‖vMat − vCMB‖ > 0", which is the hypothesis itself. The invariance across triads comes entirely from linear algebra. None of the physics is used: not the Ellis–Baldwin coefficient (it cancels), not anisotropy, not dark energy. The "special direction" is never even used, only the length of Δ. The result would hold for any two dipole fields with different vectors.
- **NOVELTY:** Known. That dipole power, the sum of squared components (C₁ ∝ |d|²), is independent of how you orient the axes is standard harmonic analysis. The central quantity in this literature is already the magnitude of the gap between the number-count dipole and the CMB dipole, e.g. the ~4.9σ excess and the ongoing debate over it. Searched: "quasar number count dipole CMB dipole velocity difference rotationally invariant dipole power Ellis-Baldwin". Nothing presents this as a new result, because it is trivial.
- **Verdict:** Don't keep it. It's a correct but empty reformulation of the hypothesis vMat ≠ vCMB.

Sources:
- [Secrest et al. 2020, arXiv:2009.14826](https://arxiv.org/abs/2009.14826)
- [Testing the Cosmological Principle with CatWISE Quasars (Bayesian), arXiv:2212.07733](https://arxiv.org/pdf/2212.07733)
- [arXiv:2212.04925](https://arxiv.org/pdf/2212.04925v1)
- [The CatWISE2020 Quasar dipole: A Reassessment, arXiv:2511.00822](https://arxiv.org/html/2511.00822v1)
- [Testing the cosmological principle with quasars, arXiv:2606.00551](https://arxiv.org/pdf/2606.00551)
- [The Cosmological Dipole in Tilted Anisotropic Universes, arXiv:2512.03867](https://arxiv.org/pdf/2512.03867)
- [Testing the Cosmological Principle: time dilation, arXiv:2305.06771](https://arxiv.org/pdf/2305.06771)
- [Oxford ORA record](https://ora.ox.ac.uk/objects/uuid:28ed9d59-98eb-4bcd-82ac-ebac079567cf/files/rvh53wz25g)
