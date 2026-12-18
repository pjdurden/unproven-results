# Every orthonormal frame sees the same positive antipodal anisotropy power in α

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [031-every-orthonormal-frame-sees-the-same-positive-antipodal-ani-try2.lean](031-every-orthonormal-frame-sees-the-same-positive-antipodal-ani-try2.lean)

## Result
Pick any orthonormal frame of sky directions (e₁, e₂, e₃). Measure α in all six directions ±eᵢ and add up the squared antipodal differences:

P(e) = Σᵢ (α(eᵢ) − α(−eᵢ))².

This number is a single positive constant P. It is the same for every frame and every orientation of the axes. No choice of axes can make the anisotropy vanish. An observer can read off P without knowing the dipole axis, the mean value α₀ or the amplitude A.

## How it follows from the hypothesis
1. A unit vector stays a unit vector when negated, and the dot product is odd: dot(−x, y) = −dot(x, y). Each frame vector eᵢ is a unit vector, and so is −eᵢ.
2. Write the dipole law at eᵢ and at −eᵢ and subtract. The α₀ terms cancel, leaving α(eᵢ) − α(−eᵢ) = 2α₀A (eᵢ·d).
3. Parseval's identity for a 3-frame gives Σᵢ (eᵢ·d)² = d·d. The frame vectors are the rows of a matrix M with M Mᵀ = 1. Because M is square, this also gives Mᵀ M = 1, so the columns are orthonormal too. A linear combination of the six column relations then gives the identity.
4. Therefore P(e) = 4α₀²A² Σᵢ (eᵢ·d)² = 4α₀²A² (d·d) = 4α₀²A², since d is a unit vector.
5. This value is positive because α₀ > 0 and A ≠ 0.

## Why the hypothesis is needed
Take a world where α is the same in every direction (α = 1/137). Every antipodal difference is zero there, so the standard frame gives P = 0. No positive P works for all frames, so Result fails in that world. The dipole form is also what makes P the same in every frame. For a general profile of α that is not a dipole, P would change with the orientation of the axes.

```lean
/-- `e` is an orthonormal frame of three sky directions. -/
def IsFrame (e : Fin 3 → Fin 3 → ℝ) : Prop :=
  ∀ i j, dot (e i) (e j) = if i = j then 1 else 0

/-- Antipodal anisotropy power of α seen along the six directions ±eᵢ of a frame. -/
def dipolePower (w : World) (e : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ i, (w.alpha (e i) - w.alpha (-(e i))) ^ 2

/-- Every orthonormal frame of sky directions sees the same strictly positive
antipodal anisotropy power in α. -/
def Result (w : World) : Prop :=
  ∃ P : ℝ, 0 < P ∧ ∀ e : Fin 3 → Fin 3 → ℝ, IsFrame e → dipolePower w e = P
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English headline and Result both say there is a P > 0 with dipolePower w e = P for every orthonormal frame e. "Can't be made to vanish by any choice of axes" and "readable without knowing d, α₀ or A" are just restatements of ∃P ∀e with P > 0, so they add nothing. The claim that P would depend on the frame for a non-dipole profile sits only in the "why needed" section. Result doesn't assert it, and it is also not quite right: only the odd part of α matters, and any odd part that is linear in n gives a frame-independent P. So there is a slight overreach in the commentary, but the result statement itself matches.
- **FROM_WILD: NO.** Result is a restatement of the hypothesis put through standard linear algebra. For a pure dipole, α(n) − α(−n) = 2α₀A(n·d), and the sum over an orthonormal frame of (eᵢ·d)² equals |d|² by Parseval. So P = 4α₀²A², which is just the squared norm of the dipole vector 2α₀A·d. The only physical content is "the dipole is nonzero", which is A ≠ 0 rewritten, and nothing new about physics follows. The negative example (isotropic α gives P = 0) only shows that "nonzero dipole" is needed for "nonzero dipole power". The modelling also loses what made Webb et al. interesting:
  - Their actual model is Δα/α = A cos θ + m, fitted to quasar absorbers at different redshifts and distances. The Lean model has no redshift or distance dependence.
  - c, ħ, ε₀ and World.charge are never used by Result. They are decoration.
  - The title's implication about the equivalence principle is absent from the formal content.
  - The fact that the dipole (ℓ=1) power is unchanged by rotation is textbook spherical-harmonic analysis: it is C₁ in CMB language, and |c| in the vector form of the dipole.
- **NOVELTY: KNOWN.** The Webb-group and follow-up papers already treat the dipole as a vector c whose magnitude |c| is the amplitude. Since |c| is frame-independent by construction, the "frame-invariant antipodal power" is that same quantity, multiplied by 4α₀², in different coordinates. My search found no paper using this exact six-direction sum, but that is a notational difference, not a new result. Searched: "dipole amplitude rotation invariant sum over orthonormal axes antipodal differences fine-structure constant dipole Webb".
- **Verdict:** Not worth keeping. It is a correct but trivial corollary: "a nonzero dipole has nonzero, rotation-invariant dipole power."

Sources:
- [Webb et al. 2010, arXiv:1008.3907](https://arxiv.org/abs/1008.3907)
- [King et al., Spatial variation in α ,  VLT/UVES, arXiv:1202.4758](https://arxiv.org/abs/1202.4758)
- [Updated constraints on spatial variations of α, arXiv:1603.04498](https://arxiv.org/abs/1603.04498)
- [Varying fine-structure constant cosmography, arXiv:2203.02781](https://arxiv.org/pdf/2203.02781)
- [Stability of fundamental couplings: a global analysis, arXiv:1701.08724](https://arxiv.org/pdf/1701.08724)
- [PRL 107, 191101](https://link.aps.org/doi/10.1103/PhysRevLett.107.191101)
