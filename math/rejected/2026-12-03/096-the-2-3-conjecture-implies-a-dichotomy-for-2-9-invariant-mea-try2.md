# The ×2,×3 conjecture implies a dichotomy for ×2,×9-invariant measures

- Hypothesis: #96 Furstenberg times 2 times 3 conjecture ([file](../../hypotheses/096-furstenberg-times-2-times-3-conjecture.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [096-the-2-3-conjecture-implies-a-dichotomy-for-2-9-invariant-mea-try2.lean](096-the-2-3-conjecture-implies-a-dichotomy-for-2-9-invariant-mea-try2.lean)

## Result
Assume Furstenberg's ×2,×3 conjecture. Let μ be a Borel probability measure on the circle ℝ/ℤ. Suppose μ is invariant under x ↦ 2x and x ↦ 9x, and ergodic for that pair, meaning every measurable set invariant under both maps is null or conull. Then one of two things holds:

- μ has density at most 2 with respect to Lebesgue measure: μ(s) ≤ 2·Leb(s) for every measurable s. In particular μ is absolutely continuous.
- μ is supported on a finite set.

No direct proof of this dichotomy for the pair (2, 9) is known. The pair (2, 9) gives a different action from (2, 3). A measure invariant under ×9 need not be invariant under ×3, and ergodicity for (2, 9) is a different condition from ergodicity for (2, 3). So the hypothesis cannot be applied to μ itself.

## How it follows from the hypothesis
1. The maps commute and compose: ×a ∘ ×b = ×(ab). So ×2∘×3 = ×3∘×2 and ×3∘×3 = ×9.
2. Define the averaged measure ν = ½(μ + (×3)₊μ). It is a probability measure.
3. ν is ×2-invariant. Because ×2 commutes with ×3 and fixes μ, we get (×2)₊(×3)₊μ = (×3)₊μ.
4. ν is ×3-invariant. (×3)₊ swaps the two halves: it sends μ to (×3)₊μ, and it sends (×3)₊μ to (×9)₊μ = μ.
5. ν is jointly ergodic for (2, 3). Take a measurable set s with 2⁻¹s = s and 3⁻¹s = s. Then 9⁻¹s = 3⁻¹(3⁻¹s) = s. The (2, 9)-ergodicity of μ gives μ(s) = 0 or μ(sᶜ) = 0. Since 3⁻¹s = s, we have ν(s) = ½(μ(s) + μ(3⁻¹s)) = μ(s), and the same holds for sᶜ.
6. The hypothesis applies to ν, so either ν is Lebesgue or ν is supported on a finite set F.
7. For every measurable t, μ(t) ≤ μ(t) + μ(3⁻¹t) = 2ν(t). If ν is Lebesgue, this is the density bound. If ν(Fᶜ) = 0, then μ(Fᶜ) = 0.

## Why the hypothesis is needed
Apart from step 6, the argument uses only preimages, pushforwards and the averaging in step 2. All of the rigidity comes from applying the ×2,×3 conjecture to ν in step 6. No proof is known that an ergodic ×2,×9-invariant measure must be absolutely continuous or finitely supported. That statement is the ×2,×9 version of Furstenberg's problem, and it is just as open. Without the hypothesis, nothing known rules out a positive-dimensional fractal measure invariant under ×2 and ×9. The conjecture is never applied to μ. It is applied to a new measure built from μ.

```lean
open MeasureTheory

/-- `μ` is ergodic for the joint ×2, ×9 action. -/
def JointlyErgodic29 (μ : Measure UnitAddCircle) : Prop :=
  ∀ s : Set UnitAddCircle, MeasurableSet s →
    timesN 2 ⁻¹' s = s → timesN 9 ⁻¹' s = s → μ s = 0 ∨ μ sᶜ = 0

/-- Every jointly ergodic ×2,×9-invariant probability measure on the circle either has
density at most 2 with respect to Lebesgue measure, or is supported on a finite set. -/
def Result : Prop :=
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (timesN 2) μ μ →
    MeasurePreserving (timesN 9) μ μ →
    JointlyErgodic29 μ →
    ((∀ s : Set UnitAddCircle, MeasurableSet s → μ s ≤ 2 * volume s) ∨
      ∃ F : Finset UnitAddCircle, μ ((F : Set UnitAddCircle)ᶜ) = 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** The English matches the Lean `Result`. Joint (2,9)-ergodicity, invariance under ×2 and ×9, and the conclusion "μ ≤ 2·Leb on every measurable set, or supported on a finite set" all line up. "In particular absolutely continuous" follows from the density bound, so it adds nothing beyond `Result`.
- **From the wild part.** The hypothesis is used in a real step: it is applied to the averaged measure ν = ½(μ + (×3)₊μ), not instantiated on μ. But this is the standard trick of passing between a semigroup and a commensurable one: ⟨2,9⟩ sits inside ⟨2,3⟩ and ×3 has order 2 on the quotient, so you average over the two cosets. The resulting statement is the ×2,×3 conjecture rewritten for an equivalent semigroup. It is not a new consequence. Experts treat the conjecture as the same problem for any multiplicatively independent pair in the same commensurability class. So this counts as a restatement or special case of the hypothesis, under a different name.
- **The conclusion is also weakened.** If μ ≤ 2·Leb, then μ is absolutely continuous and ×2-invariant. Since ×2 is exact with respect to Lebesgue measure, μ must be Lebesgue. The hypothesis therefore gives the sharp "μ = Lebesgue or finitely supported", and "density ≤ 2" is an artifact of the averaging. A result that is both repackaged and weakened is not worth keeping.
- **The rest of the proof is elementary.** Apart from the hypothesis it uses only pushforwards, commuting maps and averaging. That is decorative padding around the conjecture.
- **Novelty.** I ran one search and found no paper stating this exact (2,9) dichotomy. I believe the reduction is folklore. The literature already treats the ergodic version and the versions for related subsemigroups as equivalent formulations: Tal's survey notes the equivalence of the ergodic form, and the Pyjama Problem paper uses the subsemigroup generated by 2^m and 3^m.

Sources:
- [Tal, Furstenberg's ×2 ×3 conjecture (a short survey), arXiv 2110.05989](https://arxiv.org/pdf/2110.05989)
- [ar5iv version](https://ar5iv.labs.arxiv.org/html/2110.05989)
- [Rudolph, ×2 and ×3 invariant measures and entropy](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/64243AD8323B37089540F911F8CC77EB/S0143385700005629a.pdf/2-and-3-invariant-measures-and-entropy.pdf)
- [Pyjama Problem, arXiv 1305.1514](https://arxiv.org/pdf/1305.1514)
- [Einsiedler–Fish, arXiv 0804.3586](https://ar5iv.arxiv.org/html/0804.3586)
- [arXiv 2410.22701](https://arxiv.org/pdf/2410.22701)
