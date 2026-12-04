# Every integer linear projection of an ergodic ×2,×3-invariant measure on a torus is Lebesgue or finitely supported

- Hypothesis: #96 Furstenberg times 2 times 3 conjecture ([file](../../hypotheses/096-furstenberg-times-2-times-3-conjecture.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [096-every-integer-linear-projection-of-an-ergodic-2-3-invariant-try2.lean](096-every-integer-linear-projection-of-an-ergodic-2-3-invariant-try2.lean)

## Result
Fix a dimension d and a Borel probability measure ν on the d-torus (ℝ/ℤ)^d. Assume ν is invariant under the diagonal maps x ↦ 2x and x ↦ 3x. Assume also that ν is jointly ergodic, meaning every measurable set invariant under both maps is null or conull. Then for every integer vector a = (a_1, …, a_d), push ν forward along the character projection x ↦ a_1 x_1 + … + a_d x_d. The resulting measure on the circle is one of two things:
- Lebesgue measure, or
- a measure concentrated on finitely many points.

So whatever rigidity the circle has under joint ×2,×3 dynamics passes to every one-dimensional character projection of an ergodic measure in any dimension. This applies even when the measure on the torus has fractal-like structure.

## How it follows from the hypothesis
1. The projection p_a(x) = Σ a_i x_i is continuous on the torus, so it is Borel measurable. Its image ν_a = p_a(ν) is a probability measure on the circle, because the preimage of the whole circle is the whole torus.
2. p_a commutes with multiplication: p_a(n·x) = n·p_a(x) for every natural number n. This is because integer and natural scalar multiples commute: a_i(n x_i) = n(a_i x_i).
3. Step 2 gives p_a ∘ (×n on the torus) = (×n on the circle) ∘ p_a. Pushing ν_a forward by ×n is therefore the same as applying ×n on the torus to ν and then p_a, which returns ν_a. So ν_a is invariant under ×2 and ×3.
4. Let s be a measurable subset of the circle that is invariant under ×2 and ×3. By step 2, its preimage under p_a is a measurable subset of the torus invariant under the diagonal ×2 and ×3. Ergodicity of ν makes that preimage null or conull. By the definition of the image measure, s is null or conull for ν_a. So ν_a is jointly ergodic.
5. ν_a now satisfies every assumption of the conjecture, so ν_a is Lebesgue or concentrated on a finite set.

## Why the hypothesis is needed
Take d = 1 and a = 1. Then the Result is the conjecture for ν itself, so proving the Result outright would settle Furstenberg's open problem. Suppose there were an atomless ergodic ×2,×3-invariant measure on the circle that is not Lebesgue. Placing it in one coordinate of a torus would break the Result in every dimension. The Result does more than the hypothesis states directly, since it covers ergodic measures on tori of every dimension. The torus case reduces to the circle case only through the equivariance and factor-ergodicity argument above.

```lean
open MeasureTheory

/-- Diagonal multiplication by `n` on the `d`-torus. -/
def torusTimes (d n : ℕ) : (Fin d → UnitAddCircle) → (Fin d → UnitAddCircle) :=
  fun x i => n • x i

/-- Joint ergodicity of a measure on the `d`-torus for the diagonal ×2, ×3 action. -/
def TorusJointlyErgodic23 (d : ℕ) (ν : Measure (Fin d → UnitAddCircle)) : Prop :=
  ∀ s : Set (Fin d → UnitAddCircle), MeasurableSet s →
    torusTimes d 2 ⁻¹' s = s → torusTimes d 3 ⁻¹' s = s → ν s = 0 ∨ ν sᶜ = 0

/-- The character projection `x ↦ ∑ aᵢ xᵢ` from the `d`-torus to the circle. -/
def charProj (d : ℕ) (a : Fin d → ℤ) : (Fin d → UnitAddCircle) → UnitAddCircle :=
  fun x => ∑ i, a i • x i

def Result : Prop :=
  ∀ (d : ℕ) (ν : Measure (Fin d → UnitAddCircle)), IsProbabilityMeasure ν →
    MeasurePreserving (torusTimes d 2) ν ν →
    MeasurePreserving (torusTimes d 3) ν ν →
    TorusJointlyErgodic23 d ν →
    ∀ a : Fin d → ℤ,
      ν.map (charProj d a) = volume ∨
      ∃ F : Finset UnitAddCircle, ν.map (charProj d a) ((F : Set UnitAddCircle)ᶜ) = 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English text says the same thing as `Result`. The quantifiers over d, ν and a agree. Invariance and joint ergodicity use the same preimage-equality definition as in `Hypothesis`. "Lebesgue" is `volume` on `AddCircle 1`, and "concentrated on finitely many points" means the complement of a finite set is null. The product σ-algebra on `Fin d → UnitAddCircle` is the Borel σ-algebra, because this is a finite product of second-countable spaces. Edge cases behave correctly: a = 0 gives the Dirac mass at 0, which is finitely supported, and d = 0 is trivial. The line about "fractal-like structure" is decoration and adds no content.
- **From the wild part: no.** The proof uses the hypothesis exactly once, on the pushforward ν_a. Everything else is the standard fact that a factor of an invariant ergodic system is invariant and ergodic. p_a is a continuous homomorphism, so it commutes with ×n, and preimages of invariant sets are invariant. Setting d = 1, a = 1 gives `Hypothesis` back, so `Result` is equivalent to the conjecture. It is the conjecture plus a routine factor lemma, with nothing new in its conclusion. The generalization is cosmetic: "ergodic measure on a torus with a character projection" just builds an ergodic measure on the circle in a roundabout way. Under the rubric (restatement, or the hypothesis applied by direct instantiation) this gets a NO.
- **Novelty: known.** The fact that factors of ergodic measures are ergodic is textbook material. Projecting torus measures to the circle through characters is the standard way the ×p and ×2,×3 problem is studied on higher tori. Algom's work on (×p,×p)-invariant measures on T² and their projections is an example, as is the Rudolph–Johnson positive-entropy result and its generalizations to ℤ^d-actions on tori. I found nothing that states this particular corollary as a result, because it is too immediate to state on its own.
- **Verdict:** don't keep it. It is a trivial factor-map corollary that is equivalent to the hypothesis.

Search run: "×2 ×3 invariant measures on torus projection to circle factor Furstenberg conjecture higher dimensional tori".
Sources:
- [Actions of diagonal endomorphisms on conformally invariant measures on the 2-torus](https://arxiv.org/pdf/2001.07246)
- [Ergodic ×p-invariant measures on T² with no dimension dropping projections](https://arxiv.org/pdf/2608.29569)
- [Geometric rigidity of times-m invariant measures (Hochman)](https://arxiv.org/pdf/1008.3548)
- [Comptes Rendus note on SL₂(Z)-invariant measures on T²](https://comptes-rendus.academie-sciences.fr/mathematique/item/10.1016/j.crma.2007.04.017.pdf)
- [Counterexamples to an infinitesimal version of the Furstenberg conjecture](https://www.cambridge.org/core/journals/ergodic-theory-and-dynamical-systems/article/counterexamples-to-an-infinitesimal-version-of-the-furstenberg-conjecture/820429A09AC434119E4D51354D94692B)
