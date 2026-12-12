# Under ×2 ×3 rigidity, every ergodic non-Lebesgue measure lives on rational points with one common denominator

- Hypothesis: #96 Furstenberg times 2 times 3 conjecture ([file](../../hypotheses/096-furstenberg-times-2-times-3-conjecture.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [096-under-2-3-rigidity-every-ergodic-non-lebesgue-measure-lives-try1.lean](096-under-2-3-rigidity-every-ergodic-non-lebesgue-measure-lives-try1.lean)

## Result
Take any Borel probability measure μ on the circle ℝ/ℤ. Suppose μ is invariant under x ↦ 2x and under x ↦ 3x, and is ergodic for the two maps acting together. Then either μ is Lebesgue measure, or there is a single integer N ≥ 1 such that μ-almost every point x satisfies N·x = 0. In the second case μ sits entirely on the rational points with denominator dividing N.

## How it follows from the hypothesis
1. Apply the hypothesis. If μ is Lebesgue measure we are done. Otherwise there is a finite set F with μ(Fᶜ) = 0.
2. Let G be the atoms of μ inside F, that is, the points of F with positive mass. The points of F outside G form a finite set of null points, so they have measure 0. Together with μ(Fᶜ) = 0 this gives μ(Gᶜ) = 0.
3. The doubling map T sends atoms to atoms. The preimage T⁻¹{Ty} contains y, and T preserves μ, so μ{Ty} = μ(T⁻¹{Ty}) ≥ μ{y} > 0 (lemma `atom_image`).
4. Every atom lies in F, because a point outside F is contained in the null set Fᶜ.
5. Let x be an atom. By steps 3 and 4, every iterate Tᵏx = 2ᵏ·x stays in the finite set F (lemma `iterate_timesN_two`). By the pigeonhole principle there are a < b with 2ᵃ·x = 2ᵇ·x. Then (2ᵇ − 2ᵃ)·x = 0 with 2ᵇ − 2ᵃ ≥ 1 (lemmas `torsion_of_eq` and `atom_torsion`).
6. Choose such an n(z) for each atom z and set N = ∏_{z∈G} n(z), which is positive. Each n(z) divides N, so N·z = 0 for every z in G. The set {x : N·x ≠ 0} therefore lies inside Gᶜ, which is null by step 2.

## Why the hypothesis is needed
Without the conjecture, nothing rules out an ergodic ×2 ×3-invariant measure that has no atoms and is not Lebesgue, for example one supported on a fractal. Such a measure gives zero mass to every finite set of rational points, so it would break the Result. Ruling these measures out is exactly the open part of Furstenberg's problem. Known partial results, such as those that assume positive entropy, are not enough. The Result also implies the hypothesis back again, because the circle has only finitely many points with N·x = 0. So the Result has the full strength of the conjecture. What it adds is the arithmetic description: the measure lives on rationals, and the atoms all share one denominator.

```lean
open MeasureTheory

/-- Every jointly ergodic ×2,×3-invariant probability measure on the circle is Lebesgue
measure, or is carried by the `N`-torsion points (rationals with denominator dividing `N`)
for a single `N ≥ 1`. -/
def Result : Prop :=
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (timesN 2) μ μ →
    MeasurePreserving (timesN 3) μ μ →
    JointlyErgodic23 μ →
    (μ = volume ∨ ∃ N : ℕ, 0 < N ∧ μ {x : UnitAddCircle | N • x ≠ 0} = 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Match.** The English claim says the same thing as the Lean Result: μ is Lebesgue, or there is one N ≥ 1 with N·x = 0 for μ-almost every x. It doesn't claim more than that.

**From the wild part: no.** The Result is just the Hypothesis written a different way. The proof's own section "Why the hypothesis is needed" admits the two are equivalent, because the N-torsion subgroup of ℝ/ℤ is finite. The only step from the conjecture to the Result is a short, elementary argument:
- an atom of an invariant probability measure can only lead to finitely many atoms under ×2;
- so by pigeonhole its ×2-orbit eventually repeats;
- so the atom is a torsion (rational) point;
- multiplying the denominators together gives one common N.

All of the depth comes from the conjecture itself, and the Result adds nothing to it. The "arithmetic description" (the measure lives on rationals with a common denominator) is standard: finitely supported ergodic ×2,×3-invariant measures are known to be uniform measures on finite orbits of rational points. This is a restatement of the conjecture, which is one of the listed reasons for answering NO.

**Novelty: known.** The survey by Tal and the Downarowicz–Huczek paper both describe the atomic ergodic measures as uniform measures on finite orbits of rationals under the ×2,×3 semigroup. Downarowicz–Huczek give the example {1/5, 2/5, 3/5, 4/5}. Several papers state the conjecture in the "Lebesgue or finite support" form.

Search: "Furstenberg ×2 ×3 conjecture ergodic invariant measure finitely supported rational periodic orbit" (standard mode).
- [Tal survey, arXiv 2110.05989](https://arxiv.org/html/2110.05989v16)
- [ar5iv version of the survey](https://ar5iv.labs.arxiv.org/html/2110.05989)
- [Downarowicz–Huczek, arXiv 1901.01452](https://arxiv.org/pdf/1901.01452)
- [Formulations in complex analysis and operator algebras, arXiv 2410.22701](https://arxiv.org/pdf/2410.22701)

Verdict: don't keep it.
