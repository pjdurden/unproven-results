# The ×2 ×3 conjecture implies its base 4, base 9 version: ergodic ×4 ×9-invariant measures are absolutely continuous or finitely supported

- Hypothesis: #96 Furstenberg times 2 times 3 conjecture ([file](../../hypotheses/096-furstenberg-times-2-times-3-conjecture.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [096-the-2-3-conjecture-implies-its-base-4-base-9-version-ergodic-try2.lean](096-the-2-3-conjecture-implies-its-base-4-base-9-version-ergodic-try2.lean)

## Result
Take any Borel probability measure μ on the circle ℝ/ℤ. Suppose μ is invariant under x ↦ 4x and under x ↦ 9x, and is ergodic for the joint action: every measurable set invariant under both maps is null or conull. Then one of two things holds:
- μ is absolutely continuous with respect to Lebesgue measure, or
- μ is carried by a finite set.

So no ergodic ×4 ×9-invariant measure can be atomless and singular, such as a measure on a fractal. The ×4 ×9 problem is open in its own right. ×4 and ×9 do not generate ×2 or ×3, so the hypothesis cannot be applied to μ directly.

## How it follows from the hypothesis
1. **Measurability and invariance.** Each map x ↦ n·x is continuous, so it is measurable (`timesN_meas`). Composing preimages multiplies the factors: (×a)⁻¹((×b)⁻¹ s) = (×ba)⁻¹ s (`pre_comp`). Invariance of μ under ×n gives μ((×n)⁻¹ t) = μ(t) for measurable t (`pres`).
2. **Averaged measure.** Define ν = ¼(μ + (×2)₊μ + (×3)₊μ + (×6)₊μ) (`avg`). For measurable s, ν(s) = ¼(μ s + μ(2⁻¹s) + μ(3⁻¹s) + μ(6⁻¹s)) (`avg_apply`). It is a probability measure (`avg_prob`).
3. **ν is ×2-invariant** (`avg_mp2`). Pulling back by ×2 sends the four terms to μ(2⁻¹s), μ(4⁻¹s), μ(6⁻¹s) and μ(12⁻¹s). Now 12⁻¹s = 4⁻¹(3⁻¹s), and μ is ×4-invariant. So these equal μ(2⁻¹s), μ(s), μ(6⁻¹s) and μ(3⁻¹s), which is the same multiset of terms.
4. **ν is ×3-invariant** (`avg_mp3`). This works the same way, using 9⁻¹s and 18⁻¹s = 9⁻¹(2⁻¹s) together with ×9-invariance.
5. **ν is jointly ×2 ×3-ergodic** (`avg_erg`, `avg_inv_set`). Take a set s invariant under ×2 and ×3. Then s is also invariant under ×4 and ×9, and so is sᶜ. Joint ×4 ×9-ergodicity of μ gives μ s = 0 or μ sᶜ = 0. For an invariant set t, every term of ν(t) equals μ(t). So ν(t) = 0 whenever μ(t) = 0.
6. **Apply the hypothesis to ν.** Either ν is Lebesgue measure or ν(Fᶜ) = 0 for some finite F. In both cases use μ(t) ≤ 4ν(t). If ν is Lebesgue, every Lebesgue-null measurable set is μ-null, so μ ≪ Lebesgue. Otherwise μ(Fᶜ) = 0.

## Why the hypothesis is needed
Step 6 is the only point where anything beyond bookkeeping happens. Without the hypothesis, nothing known rules out an ergodic ×4 ×9-invariant probability measure that is atomless and singular. That gap is exactly the open part of Furstenberg's question, now for the pair (4, 9). Steps 1 to 5 move the problem from (4, 9) to (2, 3) but do not settle it. Proving Result without the hypothesis would solve the ×4 ×9 measure rigidity problem for every measure, not only the positive-entropy ones.

```lean
open MeasureTheory

/-- `μ` is ergodic for the joint ×4, ×9 action. -/
def JointlyErgodic49 (μ : Measure UnitAddCircle) : Prop :=
  ∀ s : Set UnitAddCircle, MeasurableSet s →
    timesN 4 ⁻¹' s = s → timesN 9 ⁻¹' s = s → μ s = 0 ∨ μ sᶜ = 0

/-- Every ergodic ×4 ×9-invariant Borel probability measure on the circle is absolutely
continuous with respect to Lebesgue measure, or is carried by a finite set. -/
def Result : Prop :=
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (timesN 4) μ μ →
    MeasurePreserving (timesN 9) μ μ →
    JointlyErgodic49 μ →
    (μ ≪ volume ∨ ∃ F : Finset UnitAddCircle, μ ((F : Set UnitAddCircle)ᶜ) = 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches Result: ergodic for the joint ×4, ×9 action, invariant under both maps, conclusion "≪ Lebesgue or carried by a finite set". The side remarks are accurate. The ×4 ×9 case is open, ⟨4,9⟩ does not contain 2 or 3, and the hypothesis cannot be applied to μ directly. One quirk: Result says "μ ≪ volume" instead of "μ = volume". This is weaker than the natural statement, but the gap is not interesting: an ergodic ×4×9-invariant measure that is absolutely continuous must already be Lebesgue, by standard results. The English does not overclaim.
- **From the wild part.** Without the hypothesis, the known results (Rudolph, Johnson, Host) only cover measures with positive entropy. Nothing known rules out a zero-entropy, atomless, singular, ergodic ×4×9 measure. So Result really does rest on the open part of the conjecture, and the conjecture is used in a real way, not as decoration. The hypothesis is applied to an averaged measure ν, not to μ itself, and Result is not literally a case of the (2,3) statement.
- **Novelty, and why it is not worth keeping.**
  - Furstenberg's conjecture is normally stated for every non-lacunary multiplicative semigroup, not just ⟨2,3⟩. ⟨4,9⟩ is non-lacunary, so "×4 ×9 measures are Lebesgue or atomic" is already an instance of the standard conjecture.
  - The step from (2,3) to (4,9) is the usual finite-index trick: average μ over the coset representatives {1, 2, 3, 6}. This is folklore in the measure-rigidity literature. It is the same move used to say results for ⟨p,q⟩ pass to ⟨p^m, q^m⟩.
  - Search caveat: I did not find a source that writes out "×2×3 ⇒ ×4×9" explicitly. I did find sources stating the conjecture and the known results for general non-lacunary semigroups, including finite-index subsemigroups like ⟨2^m, 3^m⟩. The "KNOWN" verdict rests on that.
- **Verdict.** It is correct and honestly conditional, but it only applies a known conjecture to one of its own cases by a routine reduction. Not worth keeping as a new result.
- **Search run:** "Furstenberg ×2 ×3 conjecture non-lacunary semigroup equivalent passing to powers ×4 ×9 invariant measure averaging".

Sources:
- [Rigidity of measures invariant under a multiplicative semigroup of polynomial growth (Einsiedler–Fish), arXiv 0804.3586](https://ar5iv.arxiv.org/html/0804.3586)
- [Rudolph, ×2 and ×3 invariant measures and entropy (ETDS)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/64243AD8323B37089540F911F8CC77EB/S0143385700005629a.pdf/2-and-3-invariant-measures-and-entropy.pdf)
- [Counterexamples to an infinitesimal version of the Furstenberg conjecture (ETDS)](https://www.cambridge.org/core/journals/ergodic-theory-and-dynamical-systems/article/abs/counterexamples-to-an-infinitesimal-version-of-the-furstenberg-conjecture/820429A09AC434119E4D51354D94692B)
- [Source cited in the hypothesis, arXiv 2110.05989](https://arxiv.org/pdf/2110.05989)
