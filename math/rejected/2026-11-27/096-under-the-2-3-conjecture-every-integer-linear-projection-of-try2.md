# Under the ×2 ×3 conjecture, every integer linear projection of an ergodic ×2 ×3 measure on a torus is Lebesgue or finite

- Hypothesis: #96 Furstenberg times 2 times 3 conjecture ([file](../../hypotheses/096-furstenberg-times-2-times-3-conjecture.md), [Lean](../../formal/H096.lean))
- Date: 2026-11-27
- Status: REJECTED
- Lean: [096-under-the-2-3-conjecture-every-integer-linear-projection-of-try2.lean](096-under-the-2-3-conjecture-every-integer-linear-projection-of-try2.lean)

## Result
Fix a dimension d and the torus 𝕋^d = (ℝ/ℤ)^d. Let ν be a Borel probability measure on 𝕋^d with two properties:
- ν is invariant under the diagonal maps x ↦ 2x and x ↦ 3x.
- ν is jointly ergodic: every measurable set invariant under both maps is null or conull.

Take any integer vector a = (a₁,…,a_d) and the circle-valued linear form a·x = a₁x₁ + … + a_d x_d. Under ν, this form is either distributed exactly by Lebesgue measure on the circle, or it is supported on a finite set.

So every one-dimensional character of an ergodic ×2 ×3 measure on any torus is either uniformly distributed or takes only finitely many values.

For example, let ν on 𝕋² be an ergodic ×2 ×3 joining of Lebesgue measure with itself, and take a = (1, −1). Then the difference x − y is either uniformly distributed or takes only finitely many values. In the second case, ν lies on finitely many translates of the diagonal.

## How it follows from the hypothesis
1. **The form is continuous.** χ_a(x) = Σ aᵢ xᵢ is a continuous map 𝕋^d → ℝ/ℤ, so it is Borel measurable.
2. **The form commutes with the maps.** For each n, χ_a(n x) = Σ aᵢ (n xᵢ) = n Σ aᵢ xᵢ = n χ_a(x), because integer and natural scalars commute on an abelian group. So χ_a ∘ (×n on 𝕋^d) = (×n on 𝕋) ∘ χ_a.
3. **The pushforward is a probability measure.** μ := χ_a₊ν has total mass 1.
4. **The pushforward is ×2 and ×3 invariant.** For n = 2 and n = 3, step 2 and `map_map` give (×n)₊μ = (χ_a ∘ ×n)₊ν = χ_a₊((×n)₊ν) = χ_a₊ν = μ.
5. **The pushforward is jointly ergodic.** Let s ⊆ 𝕋 be measurable with (×2)⁻¹s = s and (×3)⁻¹s = s. Then t = χ_a⁻¹s is measurable in 𝕋^d. By step 2, (×n)⁻¹t = χ_a⁻¹((×n)⁻¹s) = t. Ergodicity of ν gives ν t = 0 or ν tᶜ = 0, and these two numbers are μ s and μ sᶜ.
6. **Apply the hypothesis.** The ×2 ×3 conjecture applied to μ gives that μ is Lebesgue measure or μ is carried by a finite set.

## Why the hypothesis is needed
Take d = 1 and a = (1). Then χ_a is the identity map, and Result is exactly the ×2 ×3 conjecture. A proof of Result that did not use the hypothesis would therefore settle Furstenberg's open problem.

For d ≥ 2, Result controls every rank-one quotient of every ergodic ×2 ×3 measure on a higher-dimensional torus. This includes self-joinings of Lebesgue measure, where the difference x − y can have zero entropy. Rudolph-type results assume positive entropy, so they do not cover this case. Here the hypothesis is what forces these quotients to be either Lebesgue or finitely supported.

```lean
open MeasureTheory

/-- Diagonal multiplication by `n` on the torus `(ℝ/ℤ)^d`. -/
def torusTimes (d n : ℕ) : (Fin d → UnitAddCircle) → (Fin d → UnitAddCircle) :=
  fun x i => n • x i

/-- Joint ergodicity for the diagonal ×2, ×3 action on the torus. -/
def TorusJointlyErgodic23 {d : ℕ} (ν : Measure (Fin d → UnitAddCircle)) : Prop :=
  ∀ s : Set (Fin d → UnitAddCircle), MeasurableSet s →
    torusTimes d 2 ⁻¹' s = s → torusTimes d 3 ⁻¹' s = s → ν s = 0 ∨ ν sᶜ = 0

/-- The integer linear form `x ↦ a₁ x₁ + ⋯ + a_d x_d` from the torus to the circle. -/
def charMap {d : ℕ} (a : Fin d → ℤ) : (Fin d → UnitAddCircle) → UnitAddCircle :=
  fun x => ∑ i, a i • x i

/-- Every integer linear projection of a jointly ergodic diagonal ×2 ×3-invariant
probability measure on a torus is Lebesgue measure or is finitely supported. -/
def Result : Prop :=
  ∀ (d : ℕ) (ν : Measure (Fin d → UnitAddCircle)), IsProbabilityMeasure ν →
    MeasurePreserving (torusTimes d 2) ν ν →
    MeasurePreserving (torusTimes d 3) ν ν →
    TorusJointlyErgodic23 ν →
    ∀ a : Fin d → ℤ,
      (ν.map (charMap a) = volume ∨
        ∃ F : Finset UnitAddCircle, ν.map (charMap a) ((F : Set UnitAddCircle)ᶜ) = 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English summary states the Lean `Result` faithfully: a probability measure ν on 𝕋^d that is invariant under diagonal ×2 and ×3 and jointly ergodic, any integer vector a, and the conclusion that the pushforward χ_a₊ν is Lebesgue or carried by a finite set. The worked example with a = (1, −1) is also right: if x − y takes finitely many values, then ν sits on finitely many translates of the diagonal. The remark about Rudolph and entropy is commentary rather than part of the claim, and it does not overstate anything. One edge case: d = 0 is allowed, the pushforward is then the Dirac mass at 0, and the claim still holds.
- **Not from the wild part.** This is a restatement of the hypothesis made to look more general. The proof uses only standard facts about factor maps. χ_a is continuous and commutes with ×n. Pushing forward keeps total mass 1 and keeps ×2 and ×3 invariance. Preimages of jointly invariant sets are jointly invariant, so ergodicity passes to the factor. After that, the hypothesis is applied once. With d = 1 and a = (1), `Result` is exactly `Hypothesis`, and the write-up's "Why the hypothesis is needed" section says so itself. So the two statements are equivalent. Nothing new comes out of the conjecture: the torus layer is a routine factor-map wrapper around a single application of it. For example, it says nothing about ν itself on 𝕋^d, such as a joining classification, which would need far more than projections to the circle. This is a special case or restatement, so the answer is NO.
- **Novelty.** Ergodicity and invariance passing to factors is textbook ergodic theory. Equivalent forms of the conjecture and joinings of higher-rank torus actions are already in the literature. I ran one search; it turned up background on these topics but not this exact projection statement. I still rate it KNOWN in substance because it is a direct corollary that any specialist would consider immediate.
  - Tal survey, which lists equivalent formulations: [arXiv 2110.05989](https://arxiv.org/pdf/2110.05989), [html v16](https://arxiv.org/html/2110.05989v16)
  - Einsiedler–Lindenstrauss, joinings of higher-rank torus actions: [arXiv 1502.05133](https://arxiv.org/pdf/1502.05133)
  - Joinings classification exposition: [arXiv 2207.10132](https://arxiv.org/pdf/2207.10132)
  - Formulations of the ×2 ×3 conjecture: [arXiv 2410.22701](https://arxiv.org/pdf/2410.22701)
  - Rigidity of multiparameter actions: [arXiv math/0402165](https://arxiv.org/pdf/math/0402165)
- **Verdict:** not worth keeping.
