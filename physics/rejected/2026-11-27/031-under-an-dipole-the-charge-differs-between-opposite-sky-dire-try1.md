# Under an α dipole, the charge differs between opposite sky directions, but the sum of squared charges over every opposite pair is the same

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-11-27
- Status: REJECTED
- Lean: [031-under-an-dipole-the-charge-differs-between-opposite-sky-dire-try1.lean](031-under-an-dipole-the-charge-differs-between-opposite-sky-dire-try1.lean)

## Result
In a World, let e(n) = sqrt(4π ε₀ ħ c α(n)) be the elementary charge implied by measurements in sky direction n. The Result has two parts:

1. **The squared charge from opposite directions always adds to the same number.** There is a constant K such that, for every unit direction n, e(n)² + e(−n)² = K.
2. **The charge itself is not the same in opposite directions.** There is a unit direction n with e(n) ≠ e(−n).

So the charge is not even symmetric under swapping a direction with its opposite. Yet adding the squared charges from any two opposite points on the sky gives a value that is the same on every axis. Here K = 8π ε₀ ħ c α₀.

## How it follows from the hypothesis
1. Lemma `dot_neg`: n · d changes sign when n is replaced by −n.
2. Lemma `unit_neg`: if n is a unit direction, so is −n.
3. Lemma `charge_sq`: on unit directions, e(n)² = 4π ε₀ ħ c α(n). This holds because the quantity under the square root is positive, since c, ħ, ε₀ and α are all positive there.
4. **Constant antipodal sum.** By the hypothesis:
   - α(n) = α₀(1 + A n·d)
   - α(−n) = α₀(1 − A n·d)

   The dipole terms cancel, so e(n)² + e(−n)² = 4π ε₀ ħ c · 2α₀ for every unit n.
5. **Asymmetry.** Take n equal to the dipole axis d. If e(d) = e(−d), squaring both sides and applying step 3 gives:
   - 4π ε₀ ħ c α₀(1 + A) = 4π ε₀ ħ c α₀(1 − A)
   - Therefore 4π ε₀ ħ c α₀ · A = 0.

   The prefactor is positive, so A = 0. This contradicts A ≠ 0.

## Why the hypothesis is needed
Take the world with c = ħ = ε₀ = 1 and α ≡ 1, the same in every direction. There, e(n) = e(−n) for every n, so the second part of the Result fails. The asymmetry comes only from a nonzero dipole. The constant antipodal sum also depends on the dipole shape, because any non-dipolar variation of α would generally break it.

```lean
/-- Under a dipole in α, the inferred elementary charge differs between some pair of
antipodal sky directions, while e(n)^2 + e(-n)^2 is the same for every direction n. -/
def Result (w : World) : Prop :=
  (∃ K : ℝ, ∀ n : Fin 3 → ℝ, IsUnit3 n → w.charge n ^ 2 + w.charge (-n) ^ 2 = K) ∧
  ∃ n : Fin 3 → ℝ, IsUnit3 n ∧ w.charge n ≠ w.charge (-n)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. MATCH: NO.** Both parts of the Result appear in the English, but the English claims more than the Result proves.
- It states "K = 8π ε₀ ħ c α₀", but the Result only says some K exists. The Lean statement never ties K to α₀ or the constants.
- It reads e(n) = √(4π ε₀ ħ c α(n)) as "the elementary charge" varying across the sky. That is a modelling choice in `World.charge`, which holds ε₀, ħ and c fixed and puts all the variation in e. The hypothesis only says α varies, and α is dimensionless, so this tells us nothing physical about e. Calling it "the charge differs between opposite sky directions" overstates the result.
- "Any non-dipolar variation would generally break it" in "Why the hypothesis is needed" is also not part of the Result.
- Since I'm told to answer NO when unsure, the K value alone is enough to fail MATCH.

**2. FROM_WILD: NO.** The Result just restates the definition of a pure dipole.
- With α(n) = α₀(1 + A n·d), the dipole term is odd under n → −n. So α(n) + α(−n) = 2α₀ on every axis, and α(d) ≠ α(−d) exactly when A ≠ 0.
- Multiplying by the positive constant 4π ε₀ ħ c gives e(n)², and taking square roots keeps the inequality. That is the whole Result.
- None of this uses anything physically surprising about α varying. Any function of the form constant + nonzero odd linear term has these two properties, whether it describes temperature, dust or anything else.
- The constant antipodal sum comes entirely from the exact dipole form the formalisation assumes. Real fits are monopole plus dipole with noise, plus redshift dependence that this model leaves out. So the "invariant" here doesn't come from the data either.
- The counterexample in "Why the hypothesis is needed" (α ≡ const) only shows that A ≠ 0 is needed for the asymmetry. It does not show any non-trivial dependence on the wild part of the hypothesis.

**3. NOVELTY: KNOWN.** No source mentions "e(n)² + e(−n)² constant", but the content is the defining property of the dipole fit in the source literature. α is smaller in one direction and larger in the opposite one, and the dipole term cancels between antipodes. That is standard spherical-harmonic (ℓ=1) parity. Reinterpreting Δα as Δe with ε₀, ħ and c fixed is not physically meaningful, because only dimensionless α is measured.
- Search run: "fine-structure constant dipole Webb King 2010 variation of electron charge interpretation antipodal". It found the dipole papers but nothing that frames the result as charge variation or antipodal sums. That is expected, since the statement is trivial.

**Verdict:** discard. The Result is a cosmetic algebraic corollary of what a dipole is, and the "charge" framing is misleading.

Sources:
- [Webb et al. 2010, arXiv:1008.3907](https://ar5iv.labs.arxiv.org/html/1008.3907)
- [King et al. 2012, arXiv:1202.4758](https://arxiv.org/abs/1202.4758)
- [Berengut et al., arXiv:1009.0591](https://arxiv.org/pdf/1009.0591)
- [Cosmology Intertwined review, arXiv:2203.06142](https://arxiv.org/pdf/2203.06142)
