# An ergodic ×2,×3-invariant measure with no mass on rational points is Lebesgue measure

- Hypothesis: #96 Furstenberg times 2 times 3 conjecture ([file](../../hypotheses/096-furstenberg-times-2-times-3-conjecture.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [096-an-ergodic-2-3-invariant-measure-with-no-mass-on-rational-po-try1.lean](096-an-ergodic-2-3-invariant-measure-with-no-mass-on-rational-po-try1.lean)

## Result
Let μ be a Borel probability measure on the circle ℝ/ℤ. Suppose μ is invariant under x ↦ 2x and x ↦ 3x, and ergodic for the joint action. Suppose also that μ gives zero mass to every point of finite order, that is, to every rational point of the circle. Then μ is Lebesgue measure.

This is not just the conjecture with the finite-support case removed. The hypothesis only says "finitely supported". It does not say where the atoms sit, or that the support lies in the rational points. Getting from one to the other uses the dynamics of ×2 on atoms.

## How it follows from the hypothesis
1. Apply the hypothesis to μ. Either μ is Lebesgue measure, which finishes the proof, or μ(Fᶜ) = 0 for some finite set F. Assume the second case and derive a contradiction.
2. Since μ(univ) = 1 ≤ μ(F) + μ(Fᶜ) = μ(F), and μ(F) is at most the sum of the point masses over F, some point x₀ ∈ F has μ{x₀} > 0.
3. Mass does not decrease along the forward ×2 orbit. Because ×2 preserves μ, μ{2y} = μ(T₂⁻¹{2y}) ≥ μ{y}. By induction, μ{2ᵏx₀} ≥ μ{x₀} > 0 for every k.
4. So every point 2ᵏx₀ carries positive mass. Since μ(Fᶜ) = 0, every such point lies in F.
5. The map k ↦ 2ᵏx₀ sends ℕ into the finite set F, so by pigeonhole 2ⁱx₀ = 2ʲx₀ for some i ≠ j.
6. Then (2ʲ − 2ⁱ)·x₀ = 0 with 2ʲ − 2ⁱ > 0 (taking i < j). So x₀ has finite order, i.e. it is a rational point.
7. By assumption μ{x₀} = 0, which contradicts step 2.

## Why the hypothesis is needed
Without the conjecture, nothing rules out an ergodic ×2,×3-invariant measure with no atoms (for example a positive-dimensional one) that is not Lebesgue. Rudolph and Johnson proved rigidity only under a positive-entropy assumption, and the Result assumes nothing about entropy. So the Result is exactly as open as the non-atomic case of Furstenberg's conjecture. All of its content comes from step 1. Steps 2 to 7 only show that the finitely supported alternative cannot avoid the rational points.

```lean
open MeasureTheory

/-- Any ergodic ×2,×3-invariant Borel probability measure on the circle that gives
zero mass to every point of finite order (every rational point) is Lebesgue measure. -/
def Result : Prop :=
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (timesN 2) μ μ →
    MeasurePreserving (timesN 3) μ μ →
    JointlyErgodic23 μ →
    (∀ x : UnitAddCircle, ∀ n : ℕ, 0 < n → n • x = 0 → μ {x} = 0) →
    μ = volume
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim matches the Lean `Result`. Both say: an ergodic ×2,×3-invariant probability measure that gives zero mass to every point of finite order (every rational point) is Lebesgue. The English adds no extra claim.
- **From wild: no.** This is a restatement of the hypothesis, not a consequence of it. The best-known form of Furstenberg's conjecture is exactly this: a non-atomic ergodic ×2,×3-invariant measure must be Lebesgue. The `Result` is just the conjecture with the finite-support case removed.
  - Steps 2–7 only show that a finitely supported measure has its atoms at rational points (a pigeonhole argument along the ×2 orbit). That is elementary bookkeeping that turns the "Lebesgue or finitely supported" form into the "non-atomic implies Lebesgue" form.
  - The write-up itself admits this: "All of its content comes from step 1" and "the Result is exactly as open as the non-atomic case." So the hypothesis is used as an instance of itself. The only change is a slightly weaker side condition (no atoms at rational points instead of no atoms at all), and since ergodic measures are either purely atomic or atomless, the two conditions are equivalent.
  - The argument is correct, but it adds nothing mathematically.
- **Novelty: known.** Searched for: Furstenberg ×2 ×3 conjecture "non-atomic" ergodic invariant measure Lebesgue equivalent formulation.
  - Tal's survey, which is the source given for the hypothesis, states the conjecture in atomless form and says the ergodic and non-ergodic versions are equivalent: https://arxiv.org/abs/2110.05989 and https://arxiv.org/html/2110.05989v16
  - A master's thesis states it as "Lebesgue is the unique non-atomic ergodic invariant measure": https://atkm.github.io/projects/masters-paper.pdf
  - A 2024 paper uses the ergodic form, "Lebesgue or finite support": https://arxiv.org/pdf/2410.22701
  - A paper uses the "Lebesgue plus purely atomic" form: https://arxiv.org/pdf/1609.07802
- **Verdict:** not worth keeping. It is a standard equivalent form of the hypothesis.
