# Under the ×2 ×3 conjecture, atomless ergodic ×2 ×3-invariant measures are invariant under every ×n

- Hypothesis: #96 Furstenberg times 2 times 3 conjecture ([file](../../hypotheses/096-furstenberg-times-2-times-3-conjecture.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [096-under-the-2-3-conjecture-atomless-ergodic-2-3-invariant-meas-try2.lean](096-under-the-2-3-conjecture-atomless-ergodic-2-3-invariant-meas-try2.lean)

## Result

Let μ be a Borel probability measure on the circle ℝ/ℤ with all of these properties:
- μ is invariant under x ↦ 2x and under x ↦ 3x.
- μ is ergodic for the joint ×2, ×3 action.
- μ has no atoms, meaning μ{x} = 0 for every point x.

Then μ is also invariant under x ↦ n·x for every integer n ≥ 1. For example, invariance under ×2 and ×3 forces invariance under ×5, ×7 and ×10.

## How it follows from the hypothesis

1. Apply the hypothesis to μ. Either μ is Lebesgue measure, or there is a finite set F with μ(Fᶜ) = 0.
2. Rule out the finite case. By induction on finite sets, μ(G) = 0 for every finite set G. The empty set is null, and μ(G ∪ {a}) ≤ μ{a} + μ(G) = 0. So μ(F) = 0, and then 1 = μ(circle) ≤ μ(F) + μ(Fᶜ) = 0, a contradiction.
3. So μ is Lebesgue (Haar) measure. Split on n:
   - n = 1: the map is the identity, which preserves every measure.
   - n ≥ 2: Mathlib proves that x ↦ n·x is ergodic for Haar measure on `AddCircle T` (`AddCircle.ergodic_nsmul`). Ergodicity includes measure preservation.

## Why the hypothesis is needed

Without the conjecture, this statement is open. Nobody has shown that an atomless ergodic ×2 ×3-invariant measure must be ×5-invariant. Proving it would rule out exactly the exotic fractal measures that the conjecture is about.

The no-atoms assumption cannot be dropped. Take the 11 nonzero quadratic residues modulo 23, written as points r/23 on the circle. Both 2 and 3 are quadratic residues mod 23 (2 ≡ 5² and 3 ≡ 7²), so ×2 and ×3 map this set onto itself. The uniform measure on the set is therefore ×2- and ×3-invariant and ergodic. But 5 is not a quadratic residue mod 23, so ×5 moves all the mass onto the non-residues, and the measure is not ×5-invariant.

So the result depends on the conjecture's claim that Lebesgue measure is the only atomless possibility.

```lean
open MeasureTheory

/-- Every atomless, jointly ergodic, ×2- and ×3-invariant probability measure on the
circle is invariant under multiplication by every positive integer `n`. -/
def Result : Prop :=
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (timesN 2) μ μ →
    MeasurePreserving (timesN 3) μ μ →
    JointlyErgodic23 μ →
    (∀ x : UnitAddCircle, μ {x} = 0) →
    ∀ n : ℕ, 0 < n → MeasurePreserving (timesN n) μ μ
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH.** The English statement matches the Lean `Result` exactly. Both cover a probability measure that is ×2- and ×3-invariant, jointly ergodic (as defined by `JointlyErgodic23`) and has no atoms, and both conclude invariance under ×n for every n ≥ 1. The examples ×5, ×7 and ×10 are just cases of that. The no-atoms counterexample also holds up: 2 ≡ 5² and 3 ≡ 7² mod 23, 2 has order 11 mod 23, so the 11 quadratic residues form one orbit, and 5 is a non-residue. That paragraph is commentary and claims nothing beyond `Result`.
- **FROM_WILD: NO.** The hypothesis does all the work, and it is used in a trivial, instantiated way. The proof applies the conjecture to μ, rules out the finite-support case with the routine fact that a measure with no atoms gives zero mass to finite sets, and gets μ = Lebesgue. It then cites Mathlib's `AddCircle.ergodic_nsmul`, which says Lebesgue is ×n-invariant. `Result` is only the atomless case of the conjecture with the conclusion "μ = Lebesgue" swapped for something weaker, "μ is ×n-invariant for every n". That makes it a weakened special case of the hypothesis. The proof contains no new mechanism or bridge, and the deduction is about four lines. The claim "it is open without the conjecture" is true, but that alone doesn't make a corollary worth keeping.
- **NOVELTY.** One search (query: "Furstenberg ×2 ×3 invariant measure invariant under ×5 multiplicative semigroup atomless"). It found the standard background only: Rudolph–Johnson for the positive-entropy case, Furstenberg's full-support result for non-atomic measures, and the Tal survey. No source states this ×n-invariance corollary as such. That is unsurprising, since it is an immediate consequence that nobody would write up separately.
- **Verdict:** not worth keeping. It is a decorative corollary obtained by weakening the conclusion of the hypothesis.

Sources:
- [Furstenberg's Times 2, Times 3 Conjecture (a Short Survey), arXiv 2110.05989](https://arxiv.org/pdf/2110.05989)
- [ar5iv version of the same survey](https://ar5iv.labs.arxiv.org/html/2110.05989)
- [Rudolph, "2 and 3 invariant measures and entropy"](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/64243AD8323B37089540F911F8CC77EB/S0143385700005629a.pdf/2-and-3-invariant-measures-and-entropy.pdf)
- [Empirical approach to the ×2, ×3 conjecture, arXiv 1901.01452](https://arxiv.org/pdf/1901.01452)
- [Rudolph–Johnson without dynamics, arXiv 2610.07317](https://arxiv.org/pdf/2610.07317)
