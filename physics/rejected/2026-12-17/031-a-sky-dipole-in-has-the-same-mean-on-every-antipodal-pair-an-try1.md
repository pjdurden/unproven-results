# A sky dipole in α has the same mean on every antipodal pair, and no direction reaches twice that mean

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [031-a-sky-dipole-in-has-the-same-mean-on-every-antipodal-pair-an-try1.lean](031-a-sky-dipole-in-has-the-same-mean-on-every-antipodal-pair-an-try1.lean)

## Result
In any world where α varies across the sky as a true dipole, three things hold together:
1. **Anisotropy:** in at least one direction, the α measured along a line of sight differs from the α measured in the exactly opposite direction.
2. **Isotropic antipodal mean:** for any two directions n and m, α(n) + α(−n) = α(m) + α(−m). Averaging the two halves of any antipodal pair removes the anisotropy completely.
3. **Anisotropy cap:** for any two directions n and m, α(n) < α(m) + α(−m). No line of sight shows α at or above twice the sky-mean value.

Part 3 is the least obvious. A dipole model only stays physically meaningful, with α > 0 everywhere, if the dipole amplitude is below 1. That limit, together with the Cauchy–Schwarz bound on cos θ, keeps every direction strictly under twice the mean.

## How it follows from the hypothesis
1. If n is a unit vector, so is −n, and dot(−n, d) = −dot(n, d).
2. For any two unit vectors n and d, −1 ≤ n·d ≤ 1. This follows from expanding |n − d|² ≥ 0 and |n + d|² ≥ 0.
3. In the dipole form, the odd term cancels: α(n) + α(−n) = 2α₀ for every unit n. This gives part 2.
4. α is positive at the axis d and at −d. That means α₀(1 + A) > 0 and α₀(1 − A) > 0, and since α₀ > 0, we get −1 < A < 1.
5. If α(d) = α(−d), then 2α₀A = 0. This is impossible because α₀ > 0 and A ≠ 0, so the axis direction d witnesses part 1.
6. Let x = n·d. Split into the cases x ≤ 0 and x ≥ 0. In each case, write 2 − 2Ax as a sum of nonnegative products plus a strictly positive term (1 ± A). So 1 − Ax > 0, which gives α(n) = α₀(1 + Ax) < 2α₀ = α(m) + α(−m). This is part 3.

## Why the hypothesis is needed
Take a world where α is the same constant 1/137 in every direction. Then α(n) = α(−n) for every n, so part 1 fails. The proof `needs` uses exactly this world.

```lean
/-- The dipole consequence: antipodal asymmetry exists, antipodal means are isotropic,
and no direction reaches twice the antipodal mean. -/
def Result (w : World) : Prop :=
  (∃ n : Fin 3 → ℝ, IsUnit3 n ∧ w.alpha n ≠ w.alpha (-n)) ∧
  (∀ n m : Fin 3 → ℝ, IsUnit3 n → IsUnit3 m →
      w.alpha n + w.alpha (-n) = w.alpha m + w.alpha (-m)) ∧
  (∀ n m : Fin 3 → ℝ, IsUnit3 n → IsUnit3 m →
      w.alpha n < w.alpha m + w.alpha (-m))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English text says what Result says and no more: there is some direction where α differs from the opposite direction; α(n)+α(−n) is the same for every antipodal pair; and α(n) < α(m)+α(−m) for all unit n and m. Two minor points. The English calls the theorem "needs", but the Lean names it `notAlways`. Also, step 4 of the derivation gets |A| < 1 from `alpha_pos`, which is a modelling assumption of `World`, not part of the hypothesis. Neither changes the claim.
- **FROM_WILD.** Result is about the shape of the function α(n) = α₀(1 + A·n·d), not about physics:
  - Part 2 holds because the cos θ term flips sign under n → −n, so it cancels when you add the two directions. That is true of any first-order spherical harmonic.
  - Part 1 just restates A ≠ 0, using n = d as the example.
  - Part 3 is |n·d| ≤ 1 plus |A| < 1, and |A| < 1 comes from the modelling assumption that α > 0, not from anything Webb et al. claim.
  - Nothing uses c, ħ, ε₀ or `World.charge`. Those are decoration.
  - None of the wild content appears in Result: spatial variation of physics, chemistry differing by region, or failure of the equivalence principle. Swap α for any positive scalar with a dipole on the sky, such as CMB temperature or galaxy number counts, and the theorem is unchanged. This is a restatement of what "a pure dipole" means, not a consequence of constants of nature varying.
- **NOVELTY.** These facts are textbook properties of dipoles (ℓ=1 harmonics). Webb et al. 2010 and King et al. 2012 fit exactly this model, Δα/α = A cos Θ, optionally plus a monopole term. My search did not turn up the specific "antipodal mean" phrasing, but it is a triviality and not a finding.
- **Verdict:** not worth keeping. It is a correct but empty algebraic fact about cos θ, wrapped in physics language.

Sources:
- [Webb et al. 2010, arXiv:1008.3907](https://arxiv.org/abs/1008.3907)
- [ar5iv version of 1008.3907](https://ar5iv.labs.arxiv.org/html/1008.3907)
- [King et al. 2012, arXiv:1202.4758](https://arxiv.org/abs/1202.4758)
- [Bayesian critique, arXiv:1207.6223](https://arxiv.org/pdf/1207.6223)
- [Cosmology Intertwined review, arXiv:2203.06142](https://arxiv.org/pdf/2203.06142)
