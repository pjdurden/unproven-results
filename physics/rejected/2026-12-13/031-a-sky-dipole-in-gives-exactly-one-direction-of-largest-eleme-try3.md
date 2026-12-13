# A sky dipole in α gives exactly one direction of largest elementary charge and one of smallest, and they are antipodal; sightlines at 90° to the axis see the mean of the squared extremes

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [031-a-sky-dipole-in-gives-exactly-one-direction-of-largest-eleme-try3.lean](031-a-sky-dipole-in-gives-exactly-one-direction-of-largest-eleme-try3.lean)

## Result
Use the definition e(n) = √(4π ε₀ ħ c α(n)) for the elementary charge in sky direction n. If α varies across the sky as a true dipole, the following holds.

1. There is exactly one sky direction p where the charge is largest. A direction is a maximum of e if and only if it equals p.
2. The charge is smallest in exactly one direction, and that direction is the antipode −p.
3. Take any sightline m perpendicular to p, so m lies on the great circle halfway between the two extremes. There the squared charge is exactly the average of the two extreme values: e(m)² = (e(p)² + e(−p)²)/2.

This gives three predictions that can be tested together. The charge has no second local "pole". The minimum sits exactly opposite the maximum. And the equatorial great circle fixes the square of the charge in advance from the two pole values. A world with constant α breaks the first claim. A quadrupole world, with maxima at both ends of an axis, breaks the uniqueness claim as well.

## How it follows from the hypothesis
1. **Sky geometry.** For unit vectors n and p, n·p ≤ 1, because |n − p|² = 2 − 2 n·p ≥ 0. Equality n·p = 1 holds only if n = p, because the three squared differences then add to zero, so each one is zero (`dot_le_one`, `eq_of_dot_eq_one`). Applying this to −p gives n·p ≥ −1, with equality only at n = −p.
2. **From α to the charge.** The prefactor 4π ε₀ ħ c is positive and α is positive on the sky. Since the square root is strictly monotone, e(m) ≤ e(n) holds exactly when α(m) ≤ α(n) (`charge_le_iff`). Also e(n)² = 4π ε₀ ħ c α(n) (`charge_sq`).
3. **Making the amplitude positive.** The hypothesis gives α(n) = α₀(1 + A n·d) with A ≠ 0. If A < 0, rewrite this as α₀(1 + (−A) n·(−d)). Either way, α(n) = α₀(1 + B n·p) with B > 0 and p a unit vector (`main`, which reduces to `core`).
4. **Unique maximum.** By step 1, α(m) ≤ α₀(1 + B) = α(p) for every direction m. Suppose instead that n is a maximum. Then α(p) ≤ α(n), so α₀B(n·p − 1) ≥ 0, which forces n·p = 1 and therefore n = p.
5. **Unique minimum at the antipode.** The same argument with −p, using α(−p) = α₀(1 − B), shows that any minimum has n·(−p) = 1, so n = −p.
6. **Equatorial value.** If m·p = 0, then α(m) = α₀ = (α(p) + α(−p))/2. Multiplying by 4π ε₀ ħ c and applying step 2 gives the squared-charge identity.

## Why the hypothesis is needed
Uniqueness of the maximum uses both parts of the dipole claim. Because the amplitude is nonzero, α actually distinguishes directions. Because the dependence is linear in n·d, the maximum is a single point and not a ring or a pair of poles. In `needs`, α is the same everywhere, as in standard physics. Then every direction is a maximum of the charge, including −p. Uniqueness would force −p = p, so p = 0, which is not a unit vector. So the result fails in that world.

```lean
/-- The elementary charge has a unique maximizing sky direction `p`, a unique minimizing
direction which is exactly its antipode `-p`, and on the great circle perpendicular to `p`
the squared charge equals the mean of the squared extreme charges. -/
def Result (w : World) : Prop :=
  ∃ p : Fin 3 → ℝ, IsUnit3 p ∧
    (∀ n, IsUnit3 n → ((∀ m, IsUnit3 m → w.charge m ≤ w.charge n) ↔ n = p)) ∧
    (∀ n, IsUnit3 n → ((∀ m, IsUnit3 m → w.charge n ≤ w.charge m) ↔ n = -p)) ∧
    (∀ m, IsUnit3 m → dot m p = 0 →
      w.charge m ^ 2 = (w.charge p ^ 2 + w.charge (-p) ^ 2) / 2)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** Points 1–3 of the English match `Result`: a unique global maximum at p, a unique global minimum at −p, and on the equator e(m)² equals the mean of the squared extremes. But the summary says "the charge has no second local 'pole'." `Result` quantifies only over global maximisers (`∀ m, charge m ≤ charge n`). It says nothing about local extrema. For a real dipole the statement happens to be true, but it is not what was proved. So the English claims more than `Result`, and under "no more" this fails. The lines saying a quadrupole world or constant α would break the result are commentary, not formalised. Only the constant-α case is shown, via `needs`.
- **FROM_WILD.** The hypothesis is α(n) = α₀(1 + A n·d) with A ≠ 0. Everything in `Result` is basic geometry of the function n ↦ n·d on the unit sphere. It is largest only at d and smallest only at −d (Cauchy–Schwarz), and it is 0 on the great circle, so the value there is the average of the two ends. A strictly monotone map (square root times a positive constant) keeps the argmax and argmin, which gives parts 1–2. Part 3 is just "a dipole term averages to zero on its equator", stated for e² ∝ α. Nothing physical is derived. The result restates what "nonzero dipole" means, passed through e = √(4πε₀ħcα). The step from α to e is a modelling artefact. Only the dimensionless α is observable. Holding ε₀, ħ and c fixed and calling the variation a "varying e" is a units convention, not physics. The proof also never uses the anything-goes "wild" content (that chemistry differs, or that the equivalence principle fails). It only uses the functional form. The fact that `needs` breaks the result under constant α just shows the hypothesis is not vacuous. It does not make the consequence non-trivial.
- **NOVELTY.** Webb et al. fit exactly Δα/α = A cos Θ + m. Extremes at the dipole pole and its antipode, and the monopole value on the equator, are built into that model and how it is read. That a cos θ dipole has antipodal extrema and its mean on the equator is textbook (the ℓ=1 harmonic). Search: "Webb King 2011 fine-structure constant spatial dipole … antipode Keck VLT". Sources: [arXiv:1008.3907](https://arxiv.org/abs/1008.3907), [PRL 107, 191101](https://link.aps.org/doi/10.1103/PhysRevLett.107.191101), [ADS](https://ui.adsabs.harvard.edu/abs/2011PhRvL.107s1101W), [King et al. 2012, arXiv:1202.4758](https://arxiv.org/pdf/1202.4758v1.pdf).
- **Verdict: don't keep it.** The proof is correct, but the result is a restatement with nothing new in it.
