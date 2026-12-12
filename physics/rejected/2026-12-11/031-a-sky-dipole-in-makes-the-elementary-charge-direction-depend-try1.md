# A sky dipole in α makes the elementary charge direction-dependent while its antipodal sum of squares stays fixed

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [031-a-sky-dipole-in-makes-the-elementary-charge-direction-depend-try1.lean](031-a-sky-dipole-in-makes-the-elementary-charge-direction-depend-try1.lean)

## Result
Take any model universe in which the fine-structure constant follows the Webb-type dipole law. Then two things hold for the elementary charge e(n), worked out from α(n) = e²/(4π ε₀ ħ c) using absorbers in sky direction n:

1. **Fixed antipodal total.** There is one constant K such that e(n)² + e(−n)² = K for every sky direction n. Opposite patches of sky always add up to the same total charge-squared.
2. **Anisotropy.** There is a direction n where e(n) ≠ e(−n). The charge you infer looking one way differs from the charge you infer looking the opposite way.

So the anisotropy is real and can be measured, but it is perfectly antisymmetric in charge-squared. Averaging any direction with its antipode gives back an isotropic e². In particular, an all-sky average built from antipodal pairs cannot see the variation.

## How it follows from the hypothesis
1. If n is a unit vector, so is −n. Also, n ↦ n·d is odd: (−n)·d = −(n·d).
2. On unit directions α(n) > 0, and c, ħ, ε₀ > 0. So the quantity under the square root in `charge` is positive, and e(n)² = 4π ε₀ ħ c α(n).
3. From the dipole law, α(n) + α(−n) = α₀(1 + A n·d) + α₀(1 − A n·d) = 2α₀. Combined with step 2, this gives e(n)² + e(−n)² = 4π ε₀ ħ c · 2α₀ =: K, the same for every n.
4. Take n = d, the dipole axis. Suppose e(d) = e(−d). Squaring and using step 2 gives P·α(d) = P·α(−d), where P = 4π ε₀ ħ c. Then the dipole law and d·d = 1 give P α₀ (1 + A) = P α₀ (1 − A). That means P α₀ A = 0. But P α₀ > 0, so A = 0, which contradicts A ≠ 0.

## Why the hypothesis is needed
Take a universe where α is the same constant in every direction. Then e(n) = e(−n) holds identically, so part 2 of the Result fails (this is `needs`). Part 2 relies on the nonzero dipole amplitude. Part 1 relies on the dipole shape: α must be a constant plus an odd function of direction. A general anisotropic α would not keep e(n)² + e(−n)² fixed.

```lean
/-- The Result: the antipodal sum of squared inferred charges is direction independent,
yet the inferred charge itself differs between some pair of opposite sky directions. -/
def Result (w : World) : Prop :=
  (∃ K : ℝ, ∀ n : Fin 3 → ℝ, IsUnit3 n → w.charge n ^ 2 + w.charge (-n) ^ 2 = K) ∧
  (∃ n : Fin 3 → ℝ, IsUnit3 n ∧ w.charge n ≠ w.charge (-n))
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**MATCH.** The two numbered claims do match the two conjuncts of `Result`: a constant K with e(n)² + e(−n)² = K for every unit n, and some unit n with e(n) ≠ e(−n). The English then claims more than that. "The anisotropy is real and can be measured" says something about the physical world, and `Result` only covers the model. "Perfectly antisymmetric in charge-squared" and "an all-sky average built from antipodal pairs cannot see the variation" are also extra. The last one is the most misleading. Antipodal averaging removes the variation only because the variation is odd by definition, and every dipole estimator in the literature uses that same parity. Nothing about measurement follows. The "Why the hypothesis is needed" section also points to a `needs` theorem, but the Lean shown here has `notAlways`. That is a minor labelling mismatch. Because the English goes beyond the formal statement, the answer is NO.

**FROM_WILD.** `Result` is just the hypothesis restated through a definition. `World.charge` is defined so that e(n)² = P·α(n), with P = 4π ε₀ ħ c > 0 fixed. So part 1 is α(n) + α(−n) = 2α₀ scaled by P. That is true of any field of the form "constant + A·(n·d)", because n·d is odd in n. It is the statement that a pure dipole has no monopole part in its antipodal sum. Part 2 is α(d) ≠ α(−d), which A ≠ 0 gives you directly, also scaled by P. The physical content of Webb et al. (α varies at all, systematics, the equivalence principle) does no work. Pushing the variation onto e rather than onto ħ, c or ε₀ is a modelling choice the authors made. It is not physics, and α is dimensionless, so asking which constant "really" varies has no operational meaning. Any odd-plus-constant function would give the same theorem. This is a special case and restatement of the hypothesis's functional form, so the answer is NO.

**NOVELTY.** Webb et al. (arXiv:1008.3907) state the result as Δα/α = A cos θ + m. That a pure dipole is antisymmetric under n → −n, and that the antipodal sum gives back the monopole, is textbook spherical-harmonic parity. Rescaling by a fixed positive constant to get e² adds nothing. I found no paper that frames it in terms of e, but that is because the framing is trivial, not because it is new. Searched: "fine-structure constant dipole Webb 2010 variation elementary charge antipodal".

Sources:
- [Webb et al. 2010, arXiv:1008.3907](https://arxiv.org/abs/1008.3907)
- [ar5iv version](https://ar5iv.labs.arxiv.org/html/1008.3907)
- [Updated constraints on spatial variations of α, arXiv:1603.04498](https://arxiv.org/pdf/1603.04498)
- [Review of α measurements, arXiv:2506.18328](https://arxiv.org/pdf/2506.18328)

Verdict: not worth keeping.
