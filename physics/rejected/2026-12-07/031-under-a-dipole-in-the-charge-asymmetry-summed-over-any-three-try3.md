# Under a dipole in α, the charge asymmetry summed over any three perpendicular axes is the same positive number

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [031-under-a-dipole-in-the-charge-asymmetry-summed-over-any-three-try3.lean](031-under-a-dipole-in-the-charge-asymmetry-summed-over-any-three-try3.lean)

## Result
For a sky direction n, define the charge asymmetry as

  a(n) = (e(n)² − e(−n)²) / (e(n)² + e(−n)²),

where e(n) is the elementary charge implied by α along n through α = e²/(4π ε₀ ħ c). It compares the charge measured in one direction with the charge measured in the opposite direction.

The result: there is a constant K > 0 such that a(e₁)² + a(e₂)² + a(e₃)² = K for every orthonormal frame (e₁, e₂, e₃) of sky directions.

An observer who measures antipodal pairs along any three perpendicular axes always gets the same nonzero total anisotropy, whichever way the frame points. The observer never has to find the dipole axis. Since K = A², one frame is enough to give the dipole amplitude.

## How it follows from the hypothesis
1. If n is a unit vector, so is −n, and dot(−n, d) = −dot(n, d).
2. On unit directions, e(n)² = κ α(n) with κ = 4π ε₀ ħ c > 0. The square root goes away because α > 0 there.
3. Substitute the dipole form α(n) = α₀(1 + A n·d). The factor κ cancels, and the antipodal sum is α(n) + α(−n) = 2α₀ > 0. This gives a(n) = A (n·d) exactly. The mean α₀ and all the dimensionful constants drop out.
4. Let M be the matrix whose rows are e₁, e₂, e₃. Orthonormal rows give M Mᵀ = I. For a square matrix this implies Mᵀ M = I, which gives the column identities Σᵢ eᵢⱼ eᵢₖ = δⱼₖ. Expanding Σᵢ (eᵢ·d)² and taking a linear combination of these identities gives Σᵢ (eᵢ·d)² = d·d = 1.
5. So Σᵢ a(eᵢ)² = A² Σᵢ (eᵢ·d)² = A², and A² > 0 because A ≠ 0.

## Why the hypothesis is needed
Take a world where α is the same in every direction (1/137 everywhere). Then e(n) = e(−n) for every n, so every asymmetry is 0. On the standard frame the sum is 0, so there is no positive K and Result fails. A positive total anisotropy that is the same for every frame needs α to really depend on direction. In the dipole case that total is exactly the squared dipole amplitude.

```lean
/-- An orthonormal frame of three sky directions. -/
def IsFrame (e : Fin 3 → Fin 3 → ℝ) : Prop :=
  ∀ i j, dot (e i) (e j) = if i = j then 1 else 0

/-- Antipodal asymmetry of the squared elementary charge seen in direction `n`. -/
def chargeAsym (w : World) (n : Fin 3 → ℝ) : ℝ :=
  (w.charge n ^ 2 - w.charge (-n) ^ 2) / (w.charge n ^ 2 + w.charge (-n) ^ 2)

/-- Some positive number equals the total squared charge asymmetry along every orthonormal
frame of sky directions. -/
def Result (w : World) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ e : Fin 3 → Fin 3 → ℝ, IsFrame e → ∑ i, chargeAsym w (e i) ^ 2 = K
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The headline sentence matches Result: there is a K > 0 that equals Σᵢ a(eᵢ)² for every orthonormal frame. But the English also says that K = A² and that "one frame is enough to give the dipole amplitude." Result does not state either claim. It only says some positive K exists. The extra claims about what an observer can do go beyond the Lean statement. Per the "exactly, no more" rule and the unsure → NO rule, I answer NO.
- **FROM_WILD:** NO. Once you assume α(n) = α₀(1 + A n·d), the antipodal asymmetry a(n) = A n·d is the odd (ℓ = 1) part of that function. The fact that Σᵢ (eᵢ·d)² = |d|² = 1 is Parseval / Pythagoras in ℝ³. It is the rotational invariance of dipole power, which holds for any dipole field on the sphere (CMB, radio source counts, cosmic-ray anisotropy, magnetic gradient tensors). Nothing depends on α in particular, on the observational claim, or on chemistry or equivalence-principle physics. ħ, c and ε₀ are fixed, and the "charge" step only multiplies α by a constant κ, which cancels. That step is decoration. The hypothesis is used only as a functional form. Result is a special case of a geometric identity applied to that form, and its negation test (constant α gives 0) just restates "A ≠ 0." No physical content from the wild claim is used. Also, Webb et al.'s actual model is Δα/α = A cos θ (+ monopole) fitted to noisy data. In that setting the sum-of-squares estimator is known to be biased upward, so the "one frame suffices" reading is physically naive.
- **NOVELTY:** KNOWN. Recovering a dipole's amplitude from orthogonal components and summing squared projections is textbook practice. The literature discusses it explicitly, including its noise bias, e.g. "Dipoles in the Sky" (arXiv:1205.6476), the AliCPT-1 E-mode anomaly forecasts (arXiv:2604.20699) and the NVSS/WENSS radio dipole paper (arXiv:1301.5559). Webb/King define the dipole fit as A cos θ and estimate A directly, so this adds nothing to their papers.
- **Verdict:** not worth keeping. It is a trivial geometric identity wrapped in the α-dipole hypothesis.

Sources:
- [Webb et al. 2010/2011, arXiv:1008.3907](https://arxiv.org/abs/1008.3907)
- [ADS: Indications of a Spatial Variation of the Fine Structure Constant](https://ui.adsabs.harvard.edu/abs/2011PhRvL.107s1101W)
- [King et al. 2012, arXiv:1202.4758](https://arxiv.org/pdf/1202.4758v1.pdf)
- [Reanalysis, arXiv:1203.5891](https://arxiv.org/pdf/1203.5891)
- [Dipoles in the Sky, arXiv:1205.6476](https://arxiv.org/pdf/1205.6476)
- [AliCPT-1 E-mode anomalies, arXiv:2604.20699](https://arxiv.org/pdf/2604.20699)
- [Cosmic radio dipole from NVSS and WENSS, arXiv:1301.5559](https://arxiv.org/pdf/1301.5559)
- [Cosmic Radio Dipole estimators, arXiv:2010.08366](https://arxiv.org/pdf/2010.08366)
- [Magnetic gradient tensor patent US 8229688](https://image-ppubs.uspto.gov/dirsearch-public/print/downloadPdf/8229688)
