# A sky dipole in α makes the naive antipodal average of the elementary charge biased low, while the antipodal sum of e² stays fixed

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [031-a-sky-dipole-in-makes-the-naive-antipodal-average-of-the-ele-try3.lean](031-a-sky-dipole-in-makes-the-naive-antipodal-average-of-the-ele-try3.lean)

## Result
Take a model universe where c, ħ and ε₀ are the same everywhere and α varies across the sky as a true dipole. Then the elementary charge implied in direction n is e(n) = √(4π ε₀ ħ c α(n)). There is a single positive charge scale E such that:

1. For every sight line n, e(n)² + e(−n)² = 2E². The squared charges seen in opposite directions always add to the same total.
2. For every sight line n, (e(n) + e(−n))/2 ≤ E. Averaging the charge itself over opposite directions never overshoots E.
3. Along some axis the inequality is strict: (e(m) + e(−m))/2 < E. So the naive antipodal average of e strictly underestimates the universal scale.

In words: once the variation is assigned to e (because c, ħ and ε₀ are held fixed), the quantity that averages out over opposite sky directions is e², not e. If an observer combines opposite-hemisphere charge determinations linearly, the result comes out systematically low.

## How it follows from the hypothesis
1. If n is a unit direction, so is −n, and (−n)·d = −(n·d) (`neg_unit3`, `dot_neg_left`).
2. Write K = 4π ε₀ ħ c > 0 (`K_pos`). Since α > 0 on unit directions, e(n)² = K α(n) (`charge_sq`).
3. Put in the dipole form. The A terms cancel between n and −n, so e(n)² + e(−n)² = K α₀(1 + A n·d) + K α₀(1 − A n·d) = 2Kα₀. Set E = √(Kα₀) > 0. This gives part 1.
4. Both e(n) and e(−n) are nonnegative and (e(n)+e(−n))² = 2(e(n)²+e(−n)²) − (e(n)−e(−n))² ≤ 4E². So e(n)+e(−n) ≤ 2E. This gives part 2.
5. On the dipole axis m = d: e(d)² − e(−d)² = 2Kα₀A, which is not zero because K > 0, α₀ > 0 and A ≠ 0. So e(d) ≠ e(−d), the square (e(d)−e(−d))² is strictly positive, and the inequality from step 4 becomes strict. This gives part 3.

## Why the hypothesis is needed
In a world where α has the same value 1/137 in every direction, every implied charge equals the same number s. Part 1 then forces E = s, so the strict inequality in part 3 would say 2s < 2s, which is impossible. So the result fails without the dipole (`needs`). The cancellation in part 1 also depends on the variation being exactly antisymmetric about the mean, which is what the dipole form provides. A general direction-dependent α would not give a fixed antipodal sum of e².

```lean
/-- Opposite-direction charge structure: the antipodal sum of e² is a fixed 2E², the
antipodal mean of e never exceeds E, and along some axis it falls strictly below E. -/
def Result (w : World) : Prop :=
  ∃ E : ℝ, 0 < E ∧
    (∀ n, IsUnit3 n → w.charge n ^ 2 + w.charge (-n) ^ 2 = 2 * E ^ 2) ∧
    (∀ n, IsUnit3 n → w.charge n + w.charge (-n) ≤ 2 * E) ∧
    (∃ m, IsUnit3 m ∧ w.charge m + w.charge (-m) < 2 * E)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claims line up with Result. Part 1 is the antipodal sum of e² equal to 2E². Part 2 is the antipodal mean of e at most E, which is the same as the sum at most 2E. Part 3 is a strict inequality on some axis. The extra wording ("naive average biased low", "universal scale") adds interpretation but no new formal content. The "why needed" section matches the `needs` counterexample of constant α, so I accept the match.
- **The result doesn't depend on the wild part.** It reduces to two pieces of standard maths:
  - **(a) The fixed sum of e².** A linear dipole α₀(1 + A n·d) is antisymmetric about its mean, so α(n) + α(−n) = 2α₀. Since e² = Kα with K fixed, part 1 is the definition of a dipole multiplied by a constant.
  - **(b) Parts 2 and 3.** These are the concavity of the square root (Jensen's inequality, or equivalently the power-mean inequality) applied to two values with a fixed mean. The strict case needs only α(d) ≠ α(−d), which is just A ≠ 0.
  
  So the "wild" claim is used only to make α non-constant. Any non-constant α whose antipodal mean is fixed would give the same result. The physics of Webb et al. is never touched: not the amplitude, the axis, the equivalence-principle angle, or the data.
- **The physical meaning is a modelling choice.** Assigning the variation to e is a decision made by holding c, ħ and ε₀ fixed in `World`. Variation of a dimensional constant depends on the choice of units and has no operational meaning (Duff, hep-th/0208093 and 1412.2040). Only α is observable. The "biased low" conclusion about e therefore comes from that convention. Written in terms of α, it just says the mean of √α is less than √(mean of α), which no observer would mistake for a physical effect.
- **Not new.** The Jensen and power-mean inequality for √x is textbook. That a dipole cancels between opposite directions is immediate from its definition. I searched for the debate over whether varying e or c means anything beyond varying α, and found Duff's papers and Moffat's reply. Nothing there treats this as a new result.
- **Verdict:** don't keep it. It's a trivial consequence of the dipole's definition and the concavity of √, framed around a quantity (e) that the model's own conventions make unobservable.

Sources:
- [Duff, "Comment on time-variation of fundamental constants" (hep-th/0208093)](https://arxiv.org/abs/hep-th/0208093)
- [Moffat, "Comment on the Variation of Fundamental Constants" (hep-th/0208109)](https://arxiv.org/pdf/hep-th/0208109)
- [Duff, 2014 restatement (1412.2040)](https://web3.arxiv.org/pdf/1412.2040)
- [Fine-structure constant (Wikipedia)](https://www.wikipedia.org/wiki/Sommerfeld_constant)
