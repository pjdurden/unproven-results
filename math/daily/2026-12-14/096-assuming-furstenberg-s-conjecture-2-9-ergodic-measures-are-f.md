# Assuming Furstenberg's conjecture, ×2, ×9 ergodic measures are finitely supported or at most twice Lebesgue measure

- Hypothesis: #96 Furstenberg times 2 times 3 conjecture ([file](../../hypotheses/096-furstenberg-times-2-times-3-conjecture.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-14
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); proof attempts without the hypothesis failed (evidence, not proof); not reviewed by a human
- Lean: [096-assuming-furstenberg-s-conjecture-2-9-ergodic-measures-are-f.lean](096-assuming-furstenberg-s-conjecture-2-9-ergodic-measures-are-f.lean)

## Result
Let μ be a Borel probability measure on the circle ℝ/ℤ. Suppose μ is invariant under x ↦ 2x and x ↦ 9x, and ergodic for the joint action of these two maps. Then one of two things holds:
- μ is supported on a finite set, or
- μ(A) ≤ 2·Leb(A) for every Borel set A. In that case μ is absolutely continuous with density at most 2, so it gives no mass to any Lebesgue-null fractal.

The ×2, ×9 problem is a separate rigidity question. The pair (2, 9) generates a smaller multiplicative semigroup than (2, 3), so a ×2, ×9 invariant measure need not be ×3 invariant. The Hypothesis therefore cannot be applied to μ directly.

## How it follows from the hypothesis
1. Each map ×n is continuous, so it is measurable. Composition gives ×b ∘ ×a = ×(ba). Taking preimages, ×3⁻¹(×3⁻¹ A) = ×9⁻¹ A and ×3⁻¹(×2⁻¹ A) = ×2⁻¹(×3⁻¹ A).
2. Define ν = ½(μ + (×3)₊μ), so that ν(A) = ½(μ(A) + μ(×3⁻¹A)). Then ν is a probability measure.
3. ν is ×2 invariant. Because ×2 and ×3 commute and μ is ×2 invariant, ν(×2⁻¹A) = ½(μ(×2⁻¹A) + μ(×2⁻¹×3⁻¹A)) = ½(μ(A) + μ(×3⁻¹A)).
4. ν is ×3 invariant. Because μ is ×9 invariant, ν(×3⁻¹A) = ½(μ(×3⁻¹A) + μ(×9⁻¹A)) = ½(μ(×3⁻¹A) + μ(A)).
5. ν is jointly ×2, ×3 ergodic. A set S that is invariant under ×2 and ×3 is also invariant under ×9 = ×3∘×3. Ergodicity of μ then gives μ(S) = 0 or μ(Sᶜ) = 0. Since ×3⁻¹S = S and ×3⁻¹Sᶜ = Sᶜ, the same holds for ν(S) or ν(Sᶜ).
6. Apply the Hypothesis to ν.
   - If ν is Lebesgue measure, then μ(A) ≤ μ(A) + μ(×3⁻¹A) = 2ν(A) = 2·Leb(A).
   - If ν(Fᶜ) = 0 for a finite set F, then μ(Fᶜ) + μ(×3⁻¹Fᶜ) = 0, which forces μ(Fᶜ) = 0.

## Why the hypothesis is needed
Without the Hypothesis, no known argument rules out a jointly ergodic ×2, ×9 measure with infinite support that is singular, for example one carried by a Lebesgue-null fractal. Excluding such measures is the ×2, ×9 analogue of Furstenberg's problem, which is open. Rudolph–Johnson type results only cover the positive-entropy case, and neither Mathlib nor an elementary argument bounds μ by Lebesgue measure. The averaging step turns any such μ into a ×2, ×3 ergodic measure ν with μ ≤ 2ν. The Hypothesis is the only ingredient that then identifies ν, and through ν it controls μ.

```lean
open MeasureTheory

/-- `μ` is ergodic for the joint ×2, ×9 action: every measurable set that is
invariant under both maps is null or conull. -/
def JointlyErgodic29 (μ : Measure UnitAddCircle) : Prop :=
  ∀ s : Set UnitAddCircle, MeasurableSet s →
    timesN 2 ⁻¹' s = s → timesN 9 ⁻¹' s = s → μ s = 0 ∨ μ sᶜ = 0

/-- Every ×2, ×9 invariant, jointly ergodic probability measure on the circle is
bounded by twice Lebesgue measure, or is supported on a finite set. -/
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
FROM_WILD: YES
NOVELTY: NOT FOUND
NOTES:
- **Match.** The English statement says the same thing as `Result`: μ is ×2, ×9 invariant, ergodic for the joint action, a probability measure, and either μ(A) ≤ 2·Leb(A) for every Borel A or μ is supported on a finite set. The remark that μ is absolutely continuous with density at most 2 just restates the first case. It adds nothing new. The remark that the Hypothesis cannot be applied to μ directly is correct and is not a claim inside `Result`.
- **From the wild part.** The ×2, ×9 measure-rigidity problem is open. 2 and 9 are multiplicatively independent, so (2, 9) is a non-lacunary pair, and Rudolph–Johnson only covers the positive-entropy case. Without the Hypothesis nothing known rules out a singular, zero-entropy, jointly ergodic ×2, ×9 measure with infinite support. The averaging step ν = ½(μ + (×3)₊μ) produces a measure that really is ×2, ×3 invariant and ergodic, and the Hypothesis is applied to it in full, not to an instance where the answer is already known. So the result genuinely depends on the conjecture.
- **Hostile reservations (why it is weak, though it passes):**
  1. The averaging trick is one line and folklore-level: when one generating set's semigroup sits inside another's with finite index, the conjecture transfers between them. The content is a routine corollary, not a new idea.
  2. The conclusion is weaker than what the argument actually gives. If ν is Lebesgue, μ ≪ Leb and μ is ×2 invariant. Lebesgue is the only absolutely continuous ×2-invariant probability measure (×2 is exact), so μ = Leb. The "≤ 2·Leb" bound is a weaker version of that consequence. The formalisation chose a weaker conclusion, likely because it was easier to prove in Lean.
  3. The real takeaway is that "Furstenberg for (2, 3) implies Furstenberg for (2, 9)". That kind of reduction is generally taken for granted in surveys, which state the conjecture for every non-lacunary semigroup.
- **Novelty.** I ran one search: "Furstenberg conjecture ×2 ×9 invariant measure reduction to ×2 ×3 averaging non-lacunary semigroup". It found the standard background (Rudolph's entropy paper, the Bourgain–Lindenstrauss–Michel–Venkatesh paper on semigroups of polynomial growth, the Einsiedler–Fish counterexamples to an infinitesimal version) and no explicit write-up of this ×2, ×9 to ×2, ×3 averaging reduction. I record it as NOT FOUND, but it is very likely folklore.
- **Verdict:** keep only as a minor, honest conditional corollary. It is not significant, and the conclusion should be strengthened to μ = Lebesgue.

Sources:
- [Rudolph, ×2 and ×3 invariant measures and entropy (ETDS)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/64243AD8323B37089540F911F8CC77EB/S0143385700005629a.pdf/2-and-3-invariant-measures-and-entropy.pdf)
- [Bourgain–Lindenstrauss–Michel–Venkatesh, Rigidity of measures invariant under the action of a multiplicative semigroup of polynomial growth on 𝕋](https://ar5iv.arxiv.org/html/0804.3586)
- [Einsiedler–Fish, Counterexamples to an infinitesimal version of the Furstenberg conjecture](https://www.cambridge.org/core/journals/ergodic-theory-and-dynamical-systems/article/counterexamples-to-an-infinitesimal-version-of-the-furstenberg-conjecture/820429A09AC434119E4D51354D94692B)
- [arXiv 2110.05989 (source cited in the hypothesis)](https://arxiv.org/pdf/2110.05989)
