# Under the ×2 ×3 conjecture, every non-Lebesgue ergodic ×2 ×3-invariant measure lives on finitely many rational points

- Hypothesis: #96 Furstenberg times 2 times 3 conjecture ([file](../../hypotheses/096-furstenberg-times-2-times-3-conjecture.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [096-under-the-2-3-conjecture-every-non-lebesgue-ergodic-2-3-inva-try1.lean](096-under-the-2-3-conjecture-every-non-lebesgue-ergodic-2-3-inva-try1.lean)

## Result
Let μ be a Borel probability measure on the circle ℝ/ℤ that is invariant under x ↦ 2x and x ↦ 3x, and ergodic for the joint action. Then either μ is Lebesgue measure, or μ is carried by a finite set of points of finite additive order. On the circle these are exactly the rational points p/q mod 1. So every such measure other than Lebesgue is a finite atomic measure on rationals.

## How it follows from the hypothesis
1. Apply the hypothesis to μ. Either μ is Lebesgue measure, and we are done, or there is a finite set F with μ(Fᶜ) = 0.
2. Atoms lie in F. If μ{p} ≠ 0 then p ∈ F, since otherwise {p} ⊆ Fᶜ is null.
3. Atoms are pushed forward by doubling. Since ×2 preserves μ and {y} ⊆ (×2)⁻¹{2y}, we get μ{y} ≤ μ((×2)⁻¹{2y}) = μ{2y}. So μ{y} ≠ 0 implies μ{2y} ≠ 0.
4. By induction, an atom x has μ{2^k x} ≠ 0 for every k. By step 2, the whole orbit (2^k x) lies in the finite set F.
5. Pigeonhole (`Finite.exists_ne_map_eq_of_infinite`) gives a < b with 2^b x = 2^a x. Then (2^b − 2^a)x = 0 with 2^b − 2^a > 0, so x has finite additive order.
6. Let G be the set of points of F with positive mass. Every point of G has finite order (step 5). Gᶜ is contained in Fᶜ together with finitely many null singletons, so μ(Gᶜ) = 0.

## Why the hypothesis is needed
Without the conjecture nothing rules out an atomless, non-Lebesgue ergodic ×2 ×3-invariant measure. Such a measure gives zero mass to every finite set, so it would break the dichotomy. Excluding these measures is exactly Furstenberg's open problem; it is only known under extra conditions such as positive entropy (Rudolph, Johnson). The second half of the argument (finite support forces rational atoms) is what turns the hypothesis's bare "finite set" into a statement about arithmetic. The converse direction is immediate, so the Result is equivalent to the hypothesis.

```lean
open MeasureTheory

/-- Every ergodic ×2 ×3-invariant probability measure on the circle is Lebesgue, or is
carried by finitely many points of finite order (rational points). -/
def Result : Prop :=
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (timesN 2) μ μ →
    MeasurePreserving (timesN 3) μ μ →
    JointlyErgodic23 μ →
    (μ = volume ∨ ∃ F : Finset UnitAddCircle,
        (∀ x ∈ F, IsOfFinAddOrder x) ∧ μ ((F : Set UnitAddCircle)ᶜ) = 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English text says what Result says. Lebesgue, or carried by a finite set of finite-order points. On ℝ/ℤ those are exactly the rationals, so "a finite atomic measure on rationals" is the same claim. The English adds that Result is equivalent to the Hypothesis. That is true (Result ⇒ Hypothesis is immediate), so it does not overclaim.
- **From wild: no.** Result is the Hypothesis plus a standard elementary fact. If finitely many points carry a ×2-invariant probability measure, each atom has a finite ×2-orbit, so by pigeonhole it is rational. The proof itself says Result is equivalent to the Hypothesis. So this is a restatement with a trivial add-on. Everything that is open (ruling out atomless measures that are not Lebesgue) passes straight through from the Hypothesis. The "rational atoms" refinement uses only invariance and pigeonhole, not the conjecture. Nothing new comes out of the wild part.
- **Novelty: known.** The conjecture is routinely stated in this form already. The survey cited as the source (arXiv 2110.05989) says invariant measures should be Lebesgue or atomic. It also says finite minimal orbits consist of rationals with denominator coprime to 6, which is stronger than the "finite order" in Result. The Downarowicz–Huczek paper (arXiv 1901.01452) treats the atomic case the same way, as normalized counting measures on finite rational orbits.
- **Search used:** "Furstenberg ×2 ×3 conjecture ergodic invariant measure Lebesgue or atomic supported on finite orbit of rational points".
- **Sources:**
  - [Furstenberg's Times 2, Times 3 Conjecture (a Short Survey)](https://arxiv.org/html/2110.05989v16)
  - [PDF of the same survey](https://arxiv.org/pdf/2110.05989)
  - [Empirical approach to the ×2, ×3 conjecture](https://arxiv.org/pdf/1901.01452)
- **Verdict:** not worth keeping.
