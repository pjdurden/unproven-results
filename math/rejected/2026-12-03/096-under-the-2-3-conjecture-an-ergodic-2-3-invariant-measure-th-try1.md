# Under the ×2,×3 conjecture, an ergodic ×2,×3-invariant measure that is not Lebesgue lives on rational points

- Hypothesis: #96 Furstenberg times 2 times 3 conjecture ([file](../../hypotheses/096-furstenberg-times-2-times-3-conjecture.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [096-under-the-2-3-conjecture-an-ergodic-2-3-invariant-measure-th-try1.lean](096-under-the-2-3-conjecture-an-ergodic-2-3-invariant-measure-th-try1.lean)

## Result
Let μ be a Borel probability measure on the circle ℝ/ℤ. Suppose μ is invariant under x ↦ 2x and x ↦ 3x, and is ergodic for the joint action. If μ is not Lebesgue measure, then μ gives zero mass to the points of infinite order. On ℝ/ℤ those are exactly the irrational points.

Equivalently: if such a measure gives positive mass to the irrationals, it must be Lebesgue measure.

## How it follows from the hypothesis
1. The hypothesis says μ is Lebesgue or is carried by a finite set F, meaning μ(Fᶜ) = 0. Since μ ≠ Lebesgue, we are in the second case.
2. Mass does not decrease along the doubling map. A point x lies in the preimage of {2x}, and ×2 preserves μ, so μ{x} ≤ μ(×2⁻¹{2x}) = μ{2x}.
3. By induction, μ{x} ≤ μ{2ⁿx} for every n. This uses 2ⁿ⁺¹·x = 2·(2ⁿ·x).
4. Take an atom x, so μ{x} > 0. Each 2ⁿx then has positive mass, so it cannot lie in the null set Fᶜ. The whole forward orbit {2ⁿx} therefore lies in F.
5. F is finite, so the map n ↦ 2ⁿx is not injective. There are a < b with 2ᵃx = 2ᵇx. Then (2ᵇ − 2ᵃ)·x + 2ᵃx = 2ᵇx = 0 + 2ᵃx, so (2ᵇ − 2ᵃ)·x = 0 with 2ᵇ − 2ᵃ > 0. Hence every atom has finite order.
6. Let S be the set of points of infinite order. By step 5, each point of the finite set S ∩ F has mass 0, so μ(S ∩ F) = 0. Since S ⊆ (S ∩ F) ∪ Fᶜ, we get μ(S) ≤ 0 + 0.

## Why the hypothesis is needed
Without the conjecture, nothing rules out an ergodic ×2,×3-invariant measure that is neither Lebesgue nor atomic. A non-atomic measure, for example one spread over a Cantor-like set, gives every rational point mass zero. It would then put full mass on the irrational points while differing from Lebesgue, and the Result would fail. Ruling out such measures is the open content of Furstenberg's question. The proof uses the conjecture only to force finite support. All the arithmetic about orbits under doubling is built on top of that.

```lean
open MeasureTheory

/-- Every jointly ergodic ×2,×3-invariant probability measure on the circle other than
Lebesgue measure gives zero mass to the points of infinite order (the irrational points). -/
def Result : Prop :=
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (timesN 2) μ μ →
    MeasurePreserving (timesN 3) μ μ →
    JointlyErgodic23 μ →
    μ ≠ volume → μ {x : UnitAddCircle | ¬ IsOfFinAddOrder x} = 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim says what the Lean `Result` says: a jointly ergodic probability measure invariant under ×2 and ×3 that isn't Lebesgue gives zero mass to the points of infinite order. On ℝ/ℤ those are exactly the irrationals. The English adds nothing beyond that. The "why the hypothesis is needed" paragraph is commentary, not part of the claim.
- **FROM_WILD.** The Result does need the conjecture, since nothing currently known proves it outright. But it is just a slightly weaker restatement of the conjecture, which disqualifies it.
  - **It follows trivially from the hypothesis.** A finite invariant set must consist of rational points of finite order. That is the obvious pigeonhole argument on the doubling orbit, and the proof does nothing more.
  - **It is essentially equivalent to the hypothesis.** Suppose an ergodic invariant μ gives zero mass to the irrationals. Then μ lives on countably many rational points, so it is made of point masses. Since μ{x} ≤ μ{2x}, and similarly for ×3, the atoms of largest mass form a finite set that the maps carry into itself. Ergodicity then forces μ to live on that finite set, which is the hypothesis's conclusion.
  - So the Result is a known reformulation of the conjecture: "Lebesgue, or finitely supported on rationals". It is not a new consequence. The hypothesis is used only through the conclusion it hands over directly, plus elementary arithmetic about orbits.
- **NOVELTY.** The standard literature already notes that a finitely supported ergodic measure sits on a finite orbit of rationals whose denominators are coprime to both 2 and 3. The conjecture is commonly stated as "Lebesgue or atomic on rationals". Search used: "Furstenberg ×2 ×3 conjecture ergodic invariant measure Lebesgue or finitely supported on rational points".
- **Verdict:** not worth keeping. It is a near-restatement of the hypothesis.

Sources:
- [Furstenberg's Times 2, Times 3 Conjecture (a Short Survey), arXiv 2110.05989](https://arxiv.org/pdf/2110.05989)
- [HTML version of the survey](https://arxiv.org/html/2110.05989v16)
- [Empirical approach to the ×2,×3 conjecture, arXiv 1901.01452](https://arxiv.org/pdf/1901.01452)
- [Formulations of Furstenberg's ×2×3 conjecture in complex analysis and operator algebras, arXiv 2410.22701](https://arxiv.org/pdf/2410.22701)
