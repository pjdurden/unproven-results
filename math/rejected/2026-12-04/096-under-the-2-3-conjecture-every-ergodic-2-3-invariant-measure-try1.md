# Under the ×2 ×3 conjecture, every ergodic ×2 ×3-invariant measure other than Lebesgue lives on torsion points

- Hypothesis: #96 Furstenberg times 2 times 3 conjecture ([file](../../hypotheses/096-furstenberg-times-2-times-3-conjecture.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [096-under-the-2-3-conjecture-every-ergodic-2-3-invariant-measure-try1.lean](096-under-the-2-3-conjecture-every-ergodic-2-3-invariant-measure-try1.lean)

## Result
Let μ be an ergodic Borel probability measure on the circle ℝ/ℤ that is invariant under x ↦ 2x and x ↦ 3x. If μ is not Lebesgue measure, then μ is concentrated on rational points. More precisely, the set of points of infinite additive order has μ-outer measure 0.

## How it follows from the hypothesis
1. The hypothesis says μ is Lebesgue or there is a finite set F with μ(Fᶜ) = 0. Since μ is not Lebesgue, we get such an F.
2. **Atoms lie in F.** If μ{y} > 0, then y ∈ F. Otherwise {y} ⊆ Fᶜ, which gives μ{y} = 0.
3. **Doubling does not shrink atoms.** For every y, μ{y} ≤ μ{2y}. This is because {y} ⊆ (×2)⁻¹{2y}, and ×2 preserves μ.
4. **Iterating step 3.** By induction, μ{y} ≤ μ{2^k y} for every k.
5. **Atoms are torsion.** Take an atom x with μ{x} > 0. By steps 2 and 4, every point 2^k x lies in the finite set F. The map k ↦ 2^k x goes from ℕ into F, so by the pigeonhole principle 2^a x = 2^b x for some a < b. Then (2^b − 2^a) x = 0 with 2^b − 2^a > 0, so x has finite order.
6. **Conclusion.** Every point of infinite order lies either in Fᶜ or in some {y} with y ∈ F and y not torsion. In the second case μ{y} = 0, because otherwise step 5 would make y torsion. That is a finite union of null sets plus Fᶜ, so the set of non-torsion points is μ-null.

## Why the hypothesis is needed
The Result rules out every non-Lebesgue ergodic ×2 ×3-invariant measure that gives positive mass to irrational points. That includes every continuous (atomless) such measure other than Lebesgue, because a measure concentrated on the countable set ℚ/ℤ is purely atomic. So the Result already contains the content of Rudolph-type rigidity with no entropy assumption, and that is exactly the open part of Furstenberg's question. Elementary arguments do not exclude a nonatomic, non-Lebesgue ergodic ×2 ×3-invariant measure. The hypothesis is used only through step 1, the finite-support alternative. The rest is the dynamical argument in steps 2 to 5, which turns "finite support" into "support on rational points".

```lean
open MeasureTheory

/-- Every ergodic ×2 ×3-invariant Borel probability measure on the circle other than
Lebesgue measure is concentrated on points of finite additive order (rational points). -/
def Result : Prop :=
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (timesN 2) μ μ →
    MeasurePreserving (timesN 3) μ μ →
    JointlyErgodic23 μ →
    μ ≠ volume →
    μ {x : UnitAddCircle | ¬ IsOfFinAddOrder x} = 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says what Result says and nothing more. In Mathlib, `μ s` for any set is the outer measure, so "μ-outer measure 0" matches `μ {x | ¬IsOfFinAddOrder x} = 0`. In ℝ/ℤ the points of finite order are exactly the rational points, so "concentrated on rational points" is also accurate.
- **From the wild part.** Result does need the open part of the conjecture. It implies that every atomless ergodic ×2×3-invariant measure is Lebesgue, which nobody can prove today. But Result is just a slightly weaker form of the hypothesis: the hypothesis says "finite support", and Result says "support on rationals". The two are essentially equivalent. Ergodic ×2×3-invariant measures concentrated on ℚ/ℤ are purely atomic, so going back from Result to finite support is elementary. Result is also the same as the standard atomless form of the conjecture: "any atomless measure invariant under ×p and ×q is Lebesgue". Steps 2 to 5 are a routine pigeonhole argument that turns one standard formulation into another. So this is a restatement, not a consequence.
- **Novelty.** Both versions appear in the literature. The cited survey (arXiv 2110.05989) states the ergodic version: either μ is Lebesgue or its support is finite. Other sources state the atomless version: an atomless measure invariant under both maps is Lebesgue. They also list the atomic invariant measures as uniform measures on finite orbits of rational points, which is exactly what Result describes. Search used: "Furstenberg ×2 ×3 conjecture ergodic invariant measure Lebesgue or supported on finite orbit of rational points".
- **Verdict.** Not worth keeping. It is the conjecture restated.

Sources:
- [Furstenberg's Times 2, Times 3 Conjecture (a Short Survey) – arXiv 2110.05989](https://arxiv.org/pdf/2110.05989)
- [Empirical approach to the ×2,×3 conjecture – arXiv 1901.01452](https://arxiv.org/pdf/1901.01452)
- [Formulations of Furstenberg's ×2×3 conjecture in complex analysis and operator algebras – arXiv 2410.22701](https://arxiv.org/pdf/2410.22701)
- [Equidistribution from Fractals – arXiv 1302.5792](https://arxiv.org/pdf/1302.5792)
