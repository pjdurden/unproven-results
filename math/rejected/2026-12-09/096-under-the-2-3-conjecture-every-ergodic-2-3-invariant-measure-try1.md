# Under the ×2 ×3 conjecture, every ergodic ×2 ×3-invariant measure other than Lebesgue lives on the rational points

- Hypothesis: #96 Furstenberg times 2 times 3 conjecture ([file](../../hypotheses/096-furstenberg-times-2-times-3-conjecture.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [096-under-the-2-3-conjecture-every-ergodic-2-3-invariant-measure-try1.lean](096-under-the-2-3-conjecture-every-ergodic-2-3-invariant-measure-try1.lean)

## Result
Let μ be a Borel probability measure on the circle ℝ/ℤ that is invariant under x ↦ 2x and x ↦ 3x and ergodic for this joint action. If μ is not Lebesgue measure, then μ gives full mass to the rational points {q mod 1 : q ∈ ℚ}. Equivalently, the set of irrational points of the circle is μ-null.

## How it follows from the hypothesis
1. Apply the hypothesis. Either μ is Lebesgue, which we have excluded, or there is a finite set F with μ(Fᶜ) = 0.
2. Atoms do not lose mass under ×2. The singleton {y} lies inside T⁻¹{Ty} for T = ×2, and T preserves μ. So μ{y} ≤ μ{2y}. By induction, μ{x} ≤ μ{2ⁿx} for every n.
3. If μ{x} > 0, then every point 2ⁿx lies in F. A point outside F has mass at most μ(Fᶜ) = 0.
4. F is finite, so by pigeonhole there are m < n with 2ᵐx = 2ⁿx. Then (2ⁿ − 2ᵐ)x = 0, which makes x a torsion point of the circle.
5. A torsion point is rational. Lift x to a real number r. The equation N·x = 0 with N > 0 means N·r = k for some integer k, so r = k/N.
6. Now cover the irrational points by Fᶜ together with the finitely many sets {y} ∩ (irrationals) for y in F. Each of these sets is null. Fᶜ is null by step 1. For y in F, either μ{y} = 0, or y is rational by steps 2 to 5 and its piece is empty. Countable subadditivity finishes the proof.

## Why the hypothesis is needed
Without the conjecture, nothing rules out a non-Lebesgue ergodic ×2 ×3-invariant measure that gives mass to irrational points, for example a positive-dimensional fractal measure. Results of the Rudolph–Johnson type cover only measures with positive entropy, and the zero-entropy case of this statement is exactly the open part of Furstenberg's problem. The hypothesis supplies finiteness of the support. The argument above turns that finiteness into rationality using only the ×2 invariance and a pigeonhole step.

```lean
open MeasureTheory

/-- The rational points `q mod 1` of the circle. -/
def rationalPoints : Set UnitAddCircle :=
  Set.range (fun q : ℚ => (((q : ℝ)) : UnitAddCircle))

/-- Every ergodic ×2 ×3-invariant probability measure on the circle other than
Lebesgue measure is concentrated on the rational points. -/
def Result : Prop :=
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (timesN 2) μ μ →
    MeasurePreserving (timesN 3) μ μ →
    JointlyErgodic23 μ →
    μ ≠ volume →
    μ (rationalPointsᶜ) = 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English matches the Lean `Result`. It assumes a probability measure, ×2 and ×3 invariance, joint ergodicity (invariance under both maps forces null or conull), and μ ≠ Lebesgue. It concludes μ(rationalPointsᶜ) = 0, which is the claim that "the irrational points are μ-null". It does not claim more than that.
- **FROM_WILD:** The Result is a restatement of the hypothesis, not a consequence that rests on it. The hypothesis is applied once, directly, to get finite support. The rest is basic: an atom keeps its mass under ×2, so its orbit stays inside the finite set; pigeonhole then makes the point torsion, hence rational. Worse, the Result is equivalent to the conjecture. Any invariant probability measure on the countable set ℚ/ℤ is purely atomic. Mass can't sit on points whose orbits are infinite, so all the mass is on finite (periodic) orbits. These are the rationals with denominator coprime to 6. Ergodicity then forces the measure onto a single finite orbit, so it has finite support. So "μ ≠ Lebesgue ⇒ concentrated on ℚ/ℤ" is the same as "μ ≠ Lebesgue ⇒ finitely supported". Only the trivial direction of this equivalence was proved. It is the textbook reformulation of the conjecture, with nothing new.
- **NOVELTY:** The standard sources already state the conjecture as "Lebesgue, or supported on a finite set". They also note that the finite invariant sets are finite orbits of rational points, each carrying the uniform counting measure (Downarowicz–Huczek). Tal's survey states the atomless version. The "rational points" form is folklore. Searched: "Furstenberg ×2 ×3 conjecture ergodic invariant measure Lebesgue or supported on finite orbit of rational points".
- **Verdict:** Not worth keeping. It is the open conjecture in a different form, not something that follows from it.

Sources:
- [Furstenberg's Times 2, Times 3 Conjecture (a Short Survey), arXiv 2110.05989](https://arxiv.org/pdf/2110.05989)
- [Survey, HTML version](https://arxiv.org/html/2110.05989v16)
- [Empirical approach to the ×2,×3 conjecture, arXiv 1901.01452](https://arxiv.org/pdf/1901.01452)
- [Formulations of Furstenberg's ×2 ×3 conjecture in complex analysis and operator algebras, arXiv 2410.22701](https://arxiv.org/pdf/2410.22701)
- [2 and 3 invariant measures and entropy (Rudolph)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/64243AD8323B37089540F911F8CC77EB/S0143385700005629a.pdf/2-and-3-invariant-measures-and-entropy.pdf)
