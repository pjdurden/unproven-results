# Under an α dipole, antipodal averages of the elementary charge are biased low everywhere except on one great circle

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [031-under-an-dipole-antipodal-averages-of-the-elementary-charge-try3.lean](031-under-an-dipole-antipodal-averages-of-the-elementary-charge-try3.lean)

## Result
There is a sky direction d with the following property. Take any line of sight n and its opposite −n. Average the two elementary charges e(n) and e(−n) that follow from α = e²/(4π ε₀ ħ c). That average is never larger than the charge inferred from the averaged fine-structure constant (α(n)+α(−n))/2. The two are equal exactly when n is perpendicular to d. So the "charge-averaging bias" is zero on one great circle of the sky and strictly positive everywhere else. In a universe where α is the same in every direction, the bias is zero in every direction, so no such great circle exists.

## How it follows from the hypothesis
1. Write K = 4π ε₀ ħ c > 0. Then e(n) = √(K α(n)), and the charge from the averaged α is √((Kα(n) + Kα(−n))/2).
2. Lemma (`sqrt_avg_le`): for x, y ≥ 0, (√x+√y)/2 ≤ √((x+y)/2). Write s = √x and t = √y. Then the claim reduces to ((s+t)/2)² ≤ (s²+t²)/2, which is (s−t)² ≥ 0.
3. Lemma (`sqrt_avg_eq_iff`): equality holds exactly when x = y. Squaring the equality forces (s−t)² = 0, so s = t and x = s² = t² = y.
4. If n is a unit vector, so is −n, and dot(−n, d) = −dot(n, d).
5. Under the dipole, Kα(n) = Kα(−n) becomes K α₀ (1 + A n·d) = K α₀ (1 − A n·d), which is 2 K α₀ A (n·d) = 0. Because K > 0, α₀ > 0 and A ≠ 0, this holds exactly when n·d = 0.
6. Combining steps 2, 3 and 5 with the dipole axis d gives the result.

## Why the hypothesis is needed
In the world with constant α = 1/137, which does not satisfy the hypothesis, every sightline has α(n) = α(−n). So the average of the antipodal charges equals the charge from the averaged α in every direction, including n = d itself. But d·d = 1 ≠ 0, so no direction d can single out a great circle. The nonzero dipole amplitude A is what makes the equality set exactly one great circle, the dipole's equator.

```lean
/-- Elementary charge inferred from the antipodally averaged fine-structure constant
along the sightline pair `n`, `-n`. -/
def avgCharge (w : World) (n : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (4 * Real.pi * w.eps0 * w.hbar * w.c * ((w.alpha n + w.alpha (-n)) / 2))

/-- There is an axis `d` such that the antipodal mean of the elementary charge never
exceeds the charge from the antipodal mean of α, with equality exactly on the
great circle perpendicular to `d`. -/
def Result (w : World) : Prop :=
  ∃ d : Fin 3 → ℝ, IsUnit3 d ∧ ∀ n : Fin 3 → ℝ, IsUnit3 n →
    (w.charge n + w.charge (-n)) / 2 ≤ avgCharge w n ∧
    ((w.charge n + w.charge (-n)) / 2 = avgCharge w n ↔ dot n d = 0)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** Most of the English matches `Result`: there is a direction d, the antipodal mean of e is at most avgCharge, and equality holds exactly when n·d = 0. So the bias is strictly positive off the great circle. But the English also says "In a universe where α is the same in every direction … no such great circle exists." That statement is about a different world (the `notAlways` witness). It is not part of `Result`, so the English claims more than `Result` states. Two smaller problems: `Result` never says that d is the dipole axis, and "elementary charge" is only a name for √(Kα). The model never ties e to anything physical, because the World could just as well put the variation in ħ, c or ε₀. Under the "if unsure, NO" rule, this is NO.
- **FROM_WILD:**
  - The inequality half, (√x+√y)/2 ≤ √((x+y)/2), holds for any nonnegative α in any World. It is just the concavity of √ (AM ≤ QM, or Jensen's inequality). The hypothesis plays no part in it.
  - The equality half reduces to "α(n) = α(−n) iff n·d = 0". That is a direct restatement of the hypothesis: the dipole term A·(n·d) is odd, so it cancels in α(n) − α(−n). Passing α through a strictly monotone concave function adds nothing.
  - So `Result` is (known inequality) + (the definition of a dipole), with a √ wrapped around it. The hypothesis is used only to say where the parity-odd part of α vanishes. Any nonzero odd component of α would give the same kind of equality set, and nothing about variation in constants of nature is involved. There is also no physical content: no observable "charge-averaging bias" is defined, and the effect is second order in A, about A²/8, against the reported A ~ 10⁻⁵.
- **NOVELTY:** A web search for "fine-structure constant dipole antipodal average elementary charge Jensen inequality bias" found no paper with this exact framing. The results were only the standard dipole fits (Δα/α = A cosΘ + m) and the definition of α. But the mathematical content is the textbook AM–QM/Jensen inequality for √, with the equality case x = y. It also gives no new physical prediction beyond "a dipole is odd under n → −n", which is already part of the Webb et al. model. I'm marking it KNOWN because the content is textbook maths, even though no paper uses this exact framing.
- **Verdict:** Not worth keeping.

Sources:
- [Spatial variation in the fine-structure constant – new results from VLT/UVES](https://arxiv.org/pdf/1202.4758)
- [Searching for variations in the fine-structure constant … quasar absorption lines](https://arxiv.org/pdf/1202.6365)
- [A new analysis of fine-structure constant measurements and modelling errors](https://arxiv.org/pdf/1510.02536)
- [Fine-structure constant (Wikipedia)](https://www.wikipedia.org/wiki/Sommerfeld_constant)
- [Webb et al. 2010, arXiv:1008.3907](https://arxiv.org/abs/1008.3907)
