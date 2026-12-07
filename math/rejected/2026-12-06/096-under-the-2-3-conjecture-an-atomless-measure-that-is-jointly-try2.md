# Under the ×2 ×3 conjecture, an atomless measure that is jointly ergodic and invariant under ×2 and ×3 is invariant and ergodic under ×n for every n ≥ 2

- Hypothesis: #96 Furstenberg times 2 times 3 conjecture ([file](../../hypotheses/096-furstenberg-times-2-times-3-conjecture.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [096-under-the-2-3-conjecture-an-atomless-measure-that-is-jointly-try2.lean](096-under-the-2-3-conjecture-an-atomless-measure-that-is-jointly-try2.lean)

## Result
Let μ be a Borel probability measure on the circle ℝ/ℤ. Suppose that:
- μ is invariant under x ↦ 2x and under x ↦ 3x,
- μ is ergodic for the joint action of these two maps, and
- μ gives zero mass to every single point.

Then for every integer n ≥ 2, the map x ↦ nx preserves μ, and μ is ergodic for that map on its own.

So invariance under the two multipliers 2 and 3, taken together, becomes invariance under every multiplier, including 5, 7 and 10. Ergodicity also holds for each multiplier separately, including ×2 alone and ×3 alone.

## How it follows from the hypothesis
1. Apply the hypothesis to μ. Either μ is Haar (Lebesgue) measure, or some finite set F has a complement of measure zero.
2. The finite-set case cannot happen. Write F as the union of its finitely many singletons. Each singleton has measure zero, so μ(F) = 0. Together with μ(Fᶜ) = 0, this gives 1 = μ(circle) ≤ μ(F) + μ(Fᶜ) = 0, a contradiction.
3. So μ is Lebesgue measure. Mathlib proves that x ↦ nx is ergodic for Haar measure on the circle whenever n > 1 (`AddCircle.ergodic_nsmul`). Mathlib's notion of ergodicity includes preserving the measure, so both conclusions hold for every n ≥ 2.

## Why the hypothesis is needed
- **Nothing in the assumptions involves ×5.** The assumptions only constrain μ under the multipliers 2 and 3. A multiplier such as 5 or 7, which is not a product of 2s and 3s, never appears. Without the conjecture, no method is known for showing that an atomless, jointly ergodic ×2,×3-invariant measure is ×5-invariant.
- **Rudolph's theorem does not cover it.** It handles only measures of positive entropy. The zero-entropy case is exactly the open part of the conjecture.
- **Ergodicity under ×2 alone is also out of reach.** Joint ergodicity does not imply it in general, and for atomless measures it is not known without the conjecture.
- **The atomless assumption is essential.** Take the uniform measure on the orbit of 1/23 under ×2 and ×3. Modulo 23, the multipliers 2 and 3 generate the subgroup of order 11 (the quadratic residues). The number 5 is not in that subgroup, so ×5 sends this measure to a different measure. It is jointly ergodic and invariant under ×2 and ×3, but not under ×5.

```lean
open MeasureTheory

def Result : Prop :=
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (timesN 2) μ μ →
    MeasurePreserving (timesN 3) μ μ →
    JointlyErgodic23 μ → (∀ x : UnitAddCircle, μ {x} = 0) →
    ∀ n : ℕ, 2 ≤ n → Ergodic (timesN n) μ
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** The Lean statement says the same thing as the English. The point-mass condition `∀ x, μ {x} = 0` is the "atomless" assumption. Mathlib's `Ergodic` includes `MeasurePreserving`, so "invariant and ergodic under ×n" is exactly `Ergodic (timesN n) μ`. The English claims nothing beyond that.
- **From the wild part: no, because the hypothesis is only used to produce a known fact.** The proof plugs μ into the conjecture. It rules out the finite-support case in one line, since an atomless measure gives a finite set measure 0. That leaves μ = Lebesgue. The rest is Mathlib's `AddCircle.ergodic_nsmul`. So Result just restates the conjecture's conclusion more weakly: μ is Lebesgue, so μ has properties Lebesgue measure is already known to have. The conjecture does the work through one direct application, followed by standard facts. The argument has no structure beyond that. It is true that Result is not known unconditionally: ×5-invariance of atomless jointly ergodic ×2,×3 measures is open, and Rudolph–Johnson only handle positive entropy. But that is because the statement is a weaker form of the open conjecture, not because the proof adds anything. Under the "trivial, instantiated, or special case" criterion, the answer is NO.
- **Side checks.** The 1/23 counterexample holds. 2 has order 11 mod 23, 3 is a quadratic residue mod 23, and 5 is not, so the uniform measure on the orbit of 1/23 is jointly ergodic under ×2,×3 but not ×5-invariant. That only shows the atomless assumption is necessary. It does not make the result interesting.
- **Novelty.** One search turned up no source stating "conjecture ⇒ ×n-invariance for all n". It is still an immediate folklore consequence: once μ = Lebesgue, every ×n preserves it and is ergodic. That it isn't written down anywhere doesn't make it a contribution.
- **Verdict:** not worth keeping. It is a decorative corollary of the conjecture.

Sources:
- [Furstenberg's Times 2, Times 3 Conjecture (a Short Survey), arXiv 2110.05989](https://arxiv.org/pdf/2110.05989)
- [Empirical approach to the ×2,×3 conjecture, arXiv 1901.01452](https://www.arxiv.org/abs/1901.01452)
- [Formulations of Furstenberg's ×2 ×3 conjecture in complex analysis and operator algebras, arXiv 2410.22701](https://arxiv.org/pdf/2410.22701)
- [Entropic rates from eigenfunction structure for ×2 ×3, arXiv 2610.04745](https://arxiv.org/pdf/2610.04745)
