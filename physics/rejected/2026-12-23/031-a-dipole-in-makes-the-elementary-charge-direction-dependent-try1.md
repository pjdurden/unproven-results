# A dipole in α makes the elementary charge direction-dependent, but its antipodal sum of squares is the same on every axis

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [031-a-dipole-in-makes-the-elementary-charge-direction-dependent-try1.lean](031-a-dipole-in-makes-the-elementary-charge-direction-dependent-try1.lean)

## Result
Take the elementary charge e(n) inferred in sky direction n, using e² = 4π ε₀ ħ c α(n). Two things hold:

1. **The charge is not isotropic.** There is a direction n where the charge differs from the charge in the opposite direction −n.
2. **The anisotropy hides an exact invariant.** For any two lines of sight n and m, e(n)² + e(−n)² = e(m)² + e(−m)². Summing the squared charge over two opposite directions gives the same number on every axis of the sky, even though the charge itself changes from place to place.

## How it follows from the hypothesis
1. If n is a unit vector, then −n is one too, and dot(−n, d) = −dot(n, d) (`neg_unit`, `dot_neg`).
2. On unit directions α is positive. So the square root in the charge definition can be undone: e(n)² = K α(n), where K = 4π ε₀ ħ c > 0 (`charge_sq`).
3. Under the dipole law, the dipole terms cancel between opposite directions: α(n) + α(−n) = α₀(1 + A n·d) + α₀(1 − A n·d) = 2α₀ for every unit n (`alpha_sum`).
4. Multiplying step 3 by K and using step 2 gives e(n)² + e(−n)² = 2Kα₀. This does not depend on n, so any two axes give the same sum.
5. Look along the dipole axis d itself. If e(d) = e(−d), squaring gives K α₀(1 + A) = K α₀(1 − A), which means K α₀ A = 0. But K > 0, α₀ > 0 and A ≠ 0, so that is impossible. Hence the charge differs between d and −d.

## Why the hypothesis is needed
Take a world where α is the same constant 1/137 in every direction. Every input to the charge formula is then identical for n and −n, so e(n) = e(−n) for every n, and part 1 of the Result fails. The dipole, specifically the condition A ≠ 0, is what forces the anisotropy. The exact dipole form, with no other angular structure, is what makes the antipodal sum of squares the same on every axis.

```lean
/-- The inferred elementary charge is anisotropic (some direction disagrees with its
antipode), yet the antipodal sum of squared charges is the same on every sky axis. -/
def Result (w : World) : Prop :=
  (∃ n : Fin 3 → ℝ, IsUnit3 n ∧ w.charge n ≠ w.charge (-n)) ∧
  (∀ n m : Fin 3 → ℝ, IsUnit3 n → IsUnit3 m →
    w.charge n ^ 2 + w.charge (-n) ^ 2 = w.charge m ^ 2 + w.charge (-m) ^ 2)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: I recommend not keeping this. The English text says exactly what Result says. Part 1 is that some direction n has e(n) ≠ e(−n). Part 2 is that e(n)² + e(−n)² gives the same value on every axis. That match is the only thing the result has going for it.

- **Part 2 is the model's own definition, not a finding about the wild idea.** The model sets e² = Kα with K = 4πε₀ħc and fixes c, ħ and ε₀ as constants in the World structure. The hypothesis is defined as the exact form α₀(1 + A n·d). A pure cosine term always cancels between a direction and its opposite, so α(n) + α(−n) = 2α₀ is built into how the hypothesis is written. Calling this "an exact invariant hidden in the anisotropy" just restates "the dipole fit has a monopole term α₀." It is a special case of how a degree-1 spherical harmonic averages over opposite points. Nothing physical is tested, and it would hold for any quantity fit with a pure dipole.
- **Part 1 is a relabelling.** α changes with direction while ε₀, ħ and c are held fixed by the model's assumptions. So "the charge changes with direction" is the hypothesis said again in different units. That assumption is also arbitrary: by definition, only the dimensionless α can be measured. Saying the change is in e rather than ħ or c is a matter of convention, not physics. The step "A ≠ 0 ⇒ e(d) ≠ e(−d)" is one line of algebra.
- **The proof also leans on a false-to-data idealization.** The exact pure-dipole form with no other angular structure is not what Webb et al. claim. They fit a dipole, sometimes with a monopole term and sometimes scaled by distance, to noisy data at about 4σ. So Part 2 says nothing testable about real absorbers.
- **Novelty:** Both the dipole fit Δα/α = A cos Θ (with an optional monopole term) and the cancellation of a dipole between opposite directions are textbook material. The search found the original paper and follow-ups, including the distance-weighted gradient reading, but no electron-charge reading. That reading is just α = e²/(4πε₀ħc) with ε₀, ħ and c held fixed, so the absence isn't a gap worth filling.

Sources:
- [Webb et al., arXiv:1008.3907](https://arxiv.org/pdf/1008.3907)
- [Webb et al., arXiv:1008.3907 (PDF)](https://arxiv.org/pdf/1008.3907.pdf)
- [arXiv:1008.3907 v1 (SlideShare)](https://www.slideshare.net/sacani/10083907v1)
- [Berengut et al., arXiv:1009.0591](https://arxiv.org/pdf/1009.0591)
- [King et al., arXiv:1202.4758](https://arxiv.org/pdf/1202.4758v1.pdf)
- [Martins review, arXiv:1709.02923](https://arxiv.org/pdf/1709.02923)
- [arXiv:1701.08724](https://arxiv.org/pdf/1701.08724)
- [arXiv:1603.04498](https://ar5iv.arxiv.org/html/1603.04498)
- [arXiv:2203.02781](https://arxiv.org/pdf/2203.02781)
- [arXiv:2105.05208](https://arxiv.org/pdf/2105.05208)
