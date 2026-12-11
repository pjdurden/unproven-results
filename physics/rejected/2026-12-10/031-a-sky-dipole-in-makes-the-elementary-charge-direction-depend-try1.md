# A sky dipole in α makes the elementary charge direction-dependent, with an antipodal sum rule for e²

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [031-a-sky-dipole-in-makes-the-elementary-charge-direction-depend-try1.lean](031-a-sky-dipole-in-makes-the-elementary-charge-direction-depend-try1.lean)

## Result
For every world satisfying the hypothesis, the elementary charge e(n) = √(4π ε₀ ħ c α(n)) has two properties:

1. **Antipodal sum rule.** e(n)² + e(−n)² takes the same value for every sky direction n.
2. **Antipodal asymmetry.** There is a direction n where the charge measured along n differs from the charge measured along the opposite direction −n.

So the charge inferred from absorbers can differ between two opposite halves of the sky. Even so, the mean of e² over any antipodal pair is the same for every axis.

## How it follows from the hypothesis
1. Negating a unit vector gives a unit vector, and dot(−n, d) = −dot(n, d).
2. On unit directions, α(n) > 0, so the square root's argument is positive and e(n)² = 4π ε₀ ħ c · α(n).
3. From the dipole form, α(n) + α(−n) = α₀(1 + A n·d) + α₀(1 − A n·d) = 2α₀ for every unit n. Multiplying by K = 4π ε₀ ħ c gives e(n)² + e(−n)² = 2Kα₀, which does not depend on n. That proves the sum rule.
4. Take n = d, the dipole axis. Suppose e(d) = e(−d). Squaring gives K α₀ (1 + A) = K α₀ (1 − A), so K α₀ A = 0.
5. K > 0 and α₀ > 0, so A = 0. That contradicts A ≠ 0, so e(d) ≠ e(−d).

## Why the hypothesis is needed
In a world where α has the constant value 1/137, the charge is the same in every direction, so no direction has e(n) ≠ e(−n) and the Result fails. The asymmetry comes entirely from the nonzero dipole amplitude A. The sum rule comes from the dipole being exactly linear in cos θ, because the linear part cancels between n and −n. A world with a quadrupole-type α would fail the sum rule as well.

```lean
/-- The elementary charge differs between two opposite sky directions somewhere, yet
the antipodal sum of e² is the same for every axis. -/
def Result (w : World) : Prop :=
  (∀ n m : Fin 3 → ℝ, IsUnit3 n → IsUnit3 m →
      w.charge n ^ 2 + w.charge (-n) ^ 2 = w.charge m ^ 2 + w.charge (-m) ^ 2) ∧
  ∃ n : Fin 3 → ℝ, IsUnit3 n ∧ w.charge n ≠ w.charge (-n)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim says what `Result` says and nothing more. Clause 1 is "e(n)² + e(−n)² is the same for every unit n", which matches the first conjunct quantified over unit n and m. Clause 2 is "some unit n has e(n) ≠ e(−n)", which matches the existential conjunct. The extra sentence about "the mean of e² over any antipodal pair" is the same as clause 1. The "Why the hypothesis is needed" section is commentary and is not part of the claim.

- **FROM_WILD: NO.** The Result restates the hypothesis's own assumptions and adds nothing beyond them.
  - `charge` is defined as √(K·α(n)) with a fixed K = 4πε₀ħc > 0. So e² is just α multiplied by a positive constant, and both conjuncts are statements about α written in different units.
  - The sum rule says α(n) + α(−n) = 2α₀. That holds for any function of the form α₀(1 + A·n·d), because the odd part cancels. It is algebra about a pure dipole, not physics. It also depends on the Lean model being *exactly* monopole plus dipole. The actual Webb/King fits include noise, a possible redshift dependence (α varying with r cos θ), and higher multipoles, so the "sum rule" is an artefact of the idealised form. It is not something the observations could test.
  - The asymmetry clause is A ≠ 0 rewritten through a strictly monotone map, evaluated at n = d.
  - The physics framing is also not meaningful. Saying "the elementary charge is direction-dependent" is a choice of convention. Only the dimensionless α can be measured, so whether the variation is put into e, ħ, c or ε₀ is not observable. The model holds c, ħ and ε₀ fixed by fiat, which puts all of the variation into e. The "wild" part, that α actually varies, is used only to supply A ≠ 0.
  - Overall the Result is a special-case restatement of the hypothesis and does not follow from anything substantive in it.

- **NOVELTY: KNOWN.**
  - Bekenstein's framework already treats variation in α as variation in e (α̇/α = 2ε̇/ε): [Barrow/O'Toole gr-qc/9910036 context](https://arxiv.org/pdf/gr-qc/9910036), [Bekenstein-type models](https://arxiv.org/pdf/1801.08089), [Martins review](https://arxiv.org/pdf/1709.02923).
  - The dipole fit itself, a monopole plus A·cos θ, is the Webb et al. / King et al. model: [1008.3907](https://ar5iv.arxiv.org/html/1008.3907), [1202.4758](https://arxiv.org/abs/1202.4758).
  - Antipodal cancellation is a basic property of any ℓ = 1 harmonic.
  - I searched for "fine-structure constant spatial dipole Webb King varying elementary charge Bekenstein interpretation". I did not find this exact "antipodal sum rule" stated anywhere, which is likely because it is too trivial to publish.
  - On the evidence itself, Planck's constraints paper ([1406.7482](https://arxiv.org/pdf/1406.7482)) points out that the significance estimates assumed unbiased Gaussian errors.

**Verdict:** not worth keeping. It is a restatement of the dipole form passed through a positive rescaling.
