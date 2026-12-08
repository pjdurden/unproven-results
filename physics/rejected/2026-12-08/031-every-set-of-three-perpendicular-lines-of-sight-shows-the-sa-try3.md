# Every set of three perpendicular lines of sight shows the same nonzero total antipodal asymmetry in α

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [031-every-set-of-three-perpendicular-lines-of-sight-shows-the-sa-try3.lean](031-every-set-of-three-perpendicular-lines-of-sight-shows-the-sa-try3.lean)

## Result

There is a positive number K with this property. Take any three mutually perpendicular sky directions e₀, e₁, e₂. On each axis, take α in one direction minus α in the opposite direction. Square the three differences and add them. The sum is always K:

(α(e₀) − α(−e₀))² + (α(e₁) − α(−e₁))² + (α(e₂) − α(−e₂))² = K > 0.

This has two consequences:

1. **The total does not depend on the frame.** Two observatories that use different perpendicular frames get exactly the same total asymmetry.
2. **No frame hides the variation.** K is strictly positive, so no choice of three perpendicular axes makes all three look the same in both directions. However a survey lines up its three test axes, at least one axis shows the variation.

## How it follows from the hypothesis

1. Flipping a unit vector gives another unit vector, and dot(−n, d) = −dot(n, d).
2. Apply the dipole form to both n and −n. For every unit n, α(n) − α(−n) = 2 α₀ A (n · d). The mean value α₀ cancels out of the difference, and only the dipole term is left.
3. **A Parseval identity in ℝ³ (lemma `parseval3`).** Put the three triad vectors as the rows of a 3×3 matrix E.
   - Because the rows are orthonormal, E Eᵀ = 1.
   - For a square matrix this forces EᵀE = 1, so the columns are orthonormal too.
   - Combining the six independent column relations with coefficients d_j d_k gives (e₀·d)² + (e₁·d)² + (e₂·d)² = d·d.
4. Since d is a unit vector, the sum of squared differences is 4 α₀² A². So K = 4 α₀² A², the same for every triad.
5. α₀ > 0 and A ≠ 0 give K > 0.

## Why the hypothesis is needed

- **A constant α fails the Result.** If α is the same in every direction, every difference is zero. The sum for the standard coordinate triad is then 0, so no positive K exists. The theorem `needs` proves this.
- **The nonzero amplitude A is the only source of positivity.** Without it, K would be 0.
- **The exact dipole form makes the total frame independent.** The antipodal difference is exactly linear in the direction, which is what lets the Parseval identity apply. If the part of α that changes sign under n → −n also contained higher odd multipoles, such as an octupole, the three-axis sum would generally change as the frame rotates.

```lean
/-- Three mutually perpendicular unit sky directions. -/
def Triad (e0 e1 e2 : Fin 3 → ℝ) : Prop :=
  IsUnit3 e0 ∧ IsUnit3 e1 ∧ IsUnit3 e2 ∧
    dot e0 e1 = 0 ∧ dot e0 e2 = 0 ∧ dot e1 e2 = 0

/-- Difference between α seen in direction `n` and in the opposite direction. -/
def antipodalGap (w : World) (n : Fin 3 → ℝ) : ℝ := w.alpha n - w.alpha (-n)

/-- Result: the summed squared antipodal asymmetry of α over any orthogonal triad of
lines of sight is one and the same strictly positive number. -/
def Result (w : World) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ e0 e1 e2 : Fin 3 → ℝ, Triad e0 e1 e2 →
    antipodalGap w e0 ^ 2 + antipodalGap w e1 ^ 2 + antipodalGap w e2 ^ 2 = K
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English headline says the squared antipodal gaps, summed over any orthonormal triad, equal one constant K > 0. That is exactly what `Result` says. The two "consequences" (the total doesn't depend on the frame, and no triad hides the variation) are just readings of "K is the same for every triad" and "K > 0", so they add nothing new. The "why the hypothesis is needed" section also claims that an octupole would make the total frame-dependent. That is commentary and is not proved, but it isn't part of the claim either.
- **FROM_WILD, answered NO because the Result restates the hypothesis.** Under the dipole form, α(n) − α(−n) = 2α₀A(n·d) is a linear function of n. Summing (eᵢ·d)² over an orthonormal basis gives |d|², which is Parseval's identity in ℝ³. That is textbook linear algebra. Put another way, a vector's length doesn't depend on the basis you write it in, and the "dipole power" is invariant under rotation. Both facts are standard. All the physics content of the Result (frame-invariant dipole amplitude, positive because A ≠ 0) is already sitting in the hypothesis. The derivation never uses anything about α being a constant of nature. The same theorem holds for any real-valued field with a pure dipole odd part: CMB temperature, galaxy number counts, anything. Nothing about varying constants, chemistry or the equivalence principle comes into it.
- **The model is also a simplification of Webb's actual claim.** Webb et al. model Δα/α as a monopole plus a dipole that depends on redshift or distance (B(z)cos θ or B·r·cos θ). Here α is a function of direction only, so what the Result gets out of the "wild" part is even thinner.
- **NOVELTY.** That the dipole amplitude is rotationally invariant, and that the sum of squared projections onto an orthonormal basis equals |d|², is standard material (vector norms, the ℓ=1 term in a spherical-harmonic expansion). Webb-dipole papers report the dipole as a single amplitude with a direction, which already assumes the amplitude doesn't depend on the frame. My search turned up no paper that states this triad identity as a result, but there is nothing to find: it is known mathematics applied to a definition. Verdict: not worth keeping.
- **Search run:** "dipole amplitude rotationally invariant sum of squared components orthonormal basis Parseval fine-structure constant dipole Webb". Relevant hits: [arXiv:1202.4758](https://arxiv.org/abs/1202.4758) (King et al. 2012, amplitude and direction of the dipole), [arXiv:2410.07281](https://arxiv.org/abs/2410.07281) (monopole A(z) plus dipole B(z)cos θ model), [arXiv:2203.02781](https://arxiv.org/abs/2203.02781), [arXiv:1603.04498](https://arxiv.org/abs/1603.04498), [arXiv:1709.02923](https://arxiv.org/abs/1709.02923).
