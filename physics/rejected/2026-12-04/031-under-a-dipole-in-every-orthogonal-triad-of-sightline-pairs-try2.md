# Under a dipole in α, every orthogonal triad of sightline pairs measures the same dipole power, and that power is smaller than the squared antipodal sum

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [031-under-a-dipole-in-every-orthogonal-triad-of-sightline-pairs-try2.lean](031-under-a-dipole-in-every-orthogonal-triad-of-sightline-pairs-try2.lean)

## Result

For a sky direction n, the **antipodal gap** is α(n) − α(−n) and the **antipodal sum** is α(n) + α(−n). Pick any three mutually orthogonal sky directions e₁, e₂, e₃. Observe each direction and its opposite, then add the squared gaps:

P(e₁,e₂,e₃) = Σᵢ (α(eᵢ) − α(−eᵢ))².

If the hypothesis holds, two things follow:

1. **Frame independence.** P is the same for every orthonormal triad. Six sightlines in any orientation give the same total anisotropy power, and you do not need to know the dipole axis.
2. **Bound.** For every direction n, P is strictly smaller than (α(n) + α(−n))². The total anisotropy from any triad is below the squared antipodal sum along any single line of sight.

Survey data could fail either check. If the measured power changes with the choice of triad, or if it reaches or exceeds the squared antipodal sum, then no pure dipole of this form fits, for any axis or amplitude.

## How it follows from the hypothesis

1. **Negation.** If n is a unit vector, so is −n, and dot(−x, y) = −dot(x, y). These are the lemmas `isUnit3_neg` and `dot_neg_left`.
2. **Antipodal decomposition.** Substitute the dipole form at n and at −n. This gives α(n) − α(−n) = 2α₀A(n·d) and α(n) + α(−n) = 2α₀ (lemma `key`).
3. **The amplitude is capped.** Every World has α > 0 in every unit direction. At d and at −d this gives α₀(1 + A) > 0 and α₀(1 − A) > 0. Since α₀ > 0, it follows that A² < 1 (lemma `hAlt`). The hypothesis does not state this bound; it comes from combining the dipole form with positivity.
4. **Completeness of an orthonormal triad.** If e₁, e₂, e₃ are orthonormal and d is a unit vector, then (e₁·d)² + (e₂·d)² + (e₃·d)² = 1 (lemma `triad_complete`). The proof goes like this:
   - Let M be the matrix whose rows are the eᵢ. Orthonormality gives M Mᵀ = 1.
   - Then Mᵀ is a right inverse of M. For square matrices a one-sided inverse is also a two-sided inverse, so Mᵀ M = 1.
   - The entries of Mᵀ M = 1 are the column relations Σᵢ eᵢₖ eᵢₗ = δₖₗ.
   - A single `linear_combination` then gives the identity.
5. **The power is the same for every triad.** By steps 2 and 4, P = 4α₀²A²·Σᵢ(eᵢ·d)² = 4α₀²A². This value does not depend on the triad (lemma `power_eq`).
6. **The bound.** By steps 2, 3 and 5, P = 4α₀²A² < 4α₀² = (α(n) + α(−n))².

## Why the hypothesis is needed

Take the world with c = ħ = ε₀ = 1 and α(n) = exp(n₀ + n₁ + n₂). This α is positive everywhere, so the world is valid, but it is not a dipole.

Use the coordinate triad and n = (1,0,0). Write x = e and y = e⁻¹, so xy = 1. Each of the three gaps equals x − y, and the antipodal sum is x + y. The bound would need 3(x − y)² < (x + y)², which is the same as x² + y² < 4. That fails because e ≥ 2, so x² ≥ 4 already. So Result fails in this world (theorem `needs`).

In this world the anisotropy has a large odd part along all three axes at once. An exact ℓ = 1 form together with positivity does not allow that.

```lean
/-- Three sky directions forming an orthonormal triad. -/
def IsFrame (e1 e2 e3 : Fin 3 → ℝ) : Prop :=
  IsUnit3 e1 ∧ IsUnit3 e2 ∧ IsUnit3 e3 ∧ dot e1 e2 = 0 ∧ dot e1 e3 = 0 ∧ dot e2 e3 = 0

/-- Total antipodal anisotropy power seen by observing a triad of directions and
their opposites: the sum of squared differences α(e) - α(-e). -/
def dipolePower (w : World) (e1 e2 e3 : Fin 3 → ℝ) : ℝ :=
  (w.alpha e1 - w.alpha (-e1)) ^ 2 + (w.alpha e2 - w.alpha (-e2)) ^ 2 +
    (w.alpha e3 - w.alpha (-e3)) ^ 2

/-- The anisotropy power is the same for every orthonormal triad, and it is strictly
smaller than the squared antipodal sum α(n) + α(-n) along any sightline. -/
def Result (w : World) : Prop :=
  (∀ e1 e2 e3 f1 f2 f3 : Fin 3 → ℝ, IsFrame e1 e2 e3 → IsFrame f1 f2 f3 →
    dipolePower w e1 e2 e3 = dipolePower w f1 f2 f3) ∧
  (∀ e1 e2 e3 n : Fin 3 → ℝ, IsFrame e1 e2 e3 → IsUnit3 n →
    dipolePower w e1 e2 e3 < (w.alpha n + w.alpha (-n)) ^ 2)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches Result. Part 1 says the antipodal power is the same for every orthonormal triad. Part 2 says that power is strictly below (α(n)+α(−n))² for every unit n. The "survey data could fail" paragraph is just the contrapositive. The "Why the hypothesis is needed" section is about a separate theorem (`needs`), not about Result. Nothing is overclaimed.
- **From wild: no.** The wild part of the hypothesis is A ≠ 0, meaning α actually varies across the sky. Result never uses it.
  - Result also holds for a constant α (A = 0), where the power is 0 < 4α₀². The constant world in `notAlways`, which breaks the hypothesis, still satisfies Result. So Result is not evidence of the wild claim and cannot test it.
  - What does the work is the functional form "monopole plus exact ℓ=1 term". Part 1 is Parseval for an orthonormal basis: Σᵢ(eᵢ·d)² = |d|² = 1. That is the standard fact that ℓ=1 power is unchanged by rotation, the same reason the CMB dipole power C₁ doesn't depend on the frame.
  - Part 2 comes from the World's positivity rule (α > 0 in every direction). That rule gives |A| < 1, so 4α₀²A² < 4α₀². This bound is just the modelling assumption plus algebra, and it is extremely loose: the reported amplitudes are about 10⁻⁵, so the bound has no observational bite.
  - The "survey check" is also weak. Noise and any ℓ ≥ 2 structure would break frame-independence for reasons unrelated to whether α varies, so a failure would not single out the dipole claim.
- **Novelty: known.** Being invariant under rotation, and equal to the dipole amplitude squared, is textbook spherical-harmonic material. The Webb / King et al. analyses already fit Δα/α = A + B cos θ directly and report B, with no need to know the axis in advance. My search found no source using this exact six-sightline antipodal framing. The underlying mathematics is still standard, so I don't count that as new.
- **Verdict:** I would not keep this. It is basic linear algebra applied to the fitted functional form, and the wild content of the hypothesis plays no role in it.
- **Search run:** "dipole amplitude rotationally invariant sum over orthogonal axes antipodal difference fine-structure constant dipole Webb". Relevant results:
  - [arXiv:1603.04498](https://arxiv.org/abs/1603.04498) (Pinho & Martins 2016, functional form A + B cos θ, updated constraints)
  - [arXiv:1202.4758](https://ar5iv.labs.arxiv.org/html/1202.4758) (King et al., VLT/UVES dipole)
  - [arXiv:1709.02923](https://arxiv.org/pdf/1709.02923) (review of varying constants)
  - [arXiv:2506.18328](https://arxiv.org/pdf/2506.18328) (review of α measurements)
