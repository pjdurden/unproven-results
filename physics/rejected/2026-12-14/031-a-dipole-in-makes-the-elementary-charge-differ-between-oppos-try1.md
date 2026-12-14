# A dipole in α makes the elementary charge differ between opposite sky directions, while the antipodal sum of e² is the same for every axis

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [031-a-dipole-in-makes-the-elementary-charge-differ-between-oppos-try1.lean](031-a-dipole-in-makes-the-elementary-charge-differ-between-oppos-try1.lean)

## Result
In any world where α follows the dipole law, take the charge inferred from α = e²/(4π ε₀ ħ c). Two things hold:
1. There is a direction n on the sky where the charge inferred from absorbers toward n differs from the charge inferred toward −n. So e is not invariant under reversing the line of sight.
2. The sum e(n)² + e(−n)² over an antipodal pair is the same for every pair of opposite directions.

Taken together: the anisotropy in e is purely odd under reflection, so every antipodal pair gives the same average of e².

## How it follows from the hypothesis
1. Reversing one argument of the dot product flips its sign: dot(−x, y) = −dot(x, y), and likewise for the second argument. So −n is a unit vector whenever n is (`dot_neg_left`, `dot_neg_right`, `isUnit3_neg`).
2. For a unit direction n, α(n) > 0. That makes the radicand 4π ε₀ ħ c α(n) positive, so e(n)² = 4π ε₀ ħ c α(n) (`charge_sq`).
3. Unpack the hypothesis to get α₀ > 0, A ≠ 0 and a unit axis d with α(n) = α₀(1 + A n·d).
4. Anisotropy: suppose e(d) = e(−d). Squaring and using step 2 gives K α(d) = K α(−d), where K = 4π ε₀ ħ c > 0. Steps 1 and 3 turn this into K α₀ (1 + A) = K α₀ (1 − A). Subtracting gives K α₀ A = 0, which is impossible because K, α₀ and A are all nonzero.
5. Isotropic antipodal sum: by steps 1 to 3, e(n)² + e(−n)² = K α₀ (1 + A n·d) + K α₀ (1 − A n·d) = 2 K α₀. This does not depend on n, so any two antipodal pairs give the same value.

## Why the hypothesis is needed
Take a world where α is the same constant 1/137 in every direction. Then the charge inferred toward n is exactly the charge inferred toward −n, so the first part of the Result fails. Without a real dipole (A ≠ 0) nothing forces e to change when the line of sight is reversed.

```lean
def Result (w : World) : Prop :=
  (∃ n : Fin 3 → ℝ, IsUnit3 n ∧ w.charge n ≠ w.charge (-n)) ∧
  ∀ n m : Fin 3 → ℝ, IsUnit3 n → IsUnit3 m →
    w.charge n ^ 2 + w.charge (-n) ^ 2 = w.charge m ^ 2 + w.charge (-m) ^ 2
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** Part 1 of the English claim is the existential ∃ n with e(n) ≠ e(−n). Part 2 is the statement that e(n)² + e(−n)² is the same for all unit n and m. The "taken together" sentence just restates part 2 as an average, so it adds nothing beyond the Result. The English does not overclaim.
- **Not from the wild part. The Result is the hypothesis restated.** With ε₀, ħ and c fixed across the sky, `charge` is defined so that e(n)² = K·α(n), where K = 4πε₀ħc > 0. So "e varies" just renames "α varies". It is not a physical inference about the charge. Choosing which constant carries the variation is a convention, because only the dimensionless α can be measured. That means "the elementary charge differs between opposite directions" has no physical meaning beyond the hypothesis itself.
  - Part 1 follows because α(d) = α₀(1+A) ≠ α₀(1−A) = α(−d) whenever A ≠ 0.
  - Part 2 follows because α(n) + α(−n) = 2α₀, which holds for any function of the form monopole plus a term linear in n·d. That is the definition of a pure dipole: the odd part cancels when you add antipodal points. It is algebra, not physics.
  - Part 2 does not even need A ≠ 0. It holds just as well in the constant-α world used as the countermodel. The wild content (that a nonzero dipole really exists) feeds only part 1, and part 1 is a special case of the hypothesis.
- **Physics caveat.** The Webb et al. fit is Δα/α = A cos θ + monopole, and in later fits it also depends on redshift or distance. The Lean model has no redshift, so it describes an idealised, timeless sky dipole rather than what the paper actually fitted. Even so, the "antipodal sum is isotropic" result is built into that fit model by construction.
- **Novelty.** Webb et al. (2010) and King et al. (2012) parametrise the signal exactly as a monopole plus a cos θ dipole, and they test the dipole model against a monopole-only model. Any reader of those papers knows the antipodal symmetry. I found no separate statement of the result about e² because it is trivial. The variable-e versus variable-α framing is the long-standing dimensionless-constant point made by Duff and others.
- **Verdict.** Not worth keeping. It restates the hypothesis's definition, adds a units relabelling, and gets a symmetry that comes from the fit function rather than from nature.

Sources:
- [Webb et al. 2010, arXiv:1008.3907](https://arxiv.org/abs/1008.3907) ([ar5iv](https://ar5iv.labs.arxiv.org/html/1008.3907), [PRL/ADS](https://ui.adsabs.harvard.edu/abs/2011PhRvL.107s1101W))
- [King et al. 2012, arXiv:1202.4758](https://ar5iv.labs.arxiv.org/html/1202.4758)
- [Cosmology Intertwined review, arXiv:2203.06142](https://arxiv.org/pdf/2203.06142)
