# Erdős-avoiding sets can be taken inside [0,1] with measure arbitrarily close to 1

- Hypothesis: #57 Erdos similarity conjecture ([file](../../hypotheses/057-erdos-similarity-conjecture.md), [Lean](../../formal/H057.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [057-erd-s-avoiding-sets-can-be-taken-inside-0-1-with-measure-arb-try1.lean](057-erd-s-avoiding-sets-can-be-taken-inside-0-1-with-measure-arb-try1.lean)

## Result
For every infinite set A ⊆ ℝ and every ε > 0, there is a Borel measurable set F ⊆ [0,1] with Lebesgue measure greater than 1 − ε that contains no affine copy x + tA with t ≠ 0.

The hypothesis only promises some avoiding set of positive measure, possibly very small and spread over all of ℝ. The result says that avoiding sets can fill almost all of the unit interval.

## How it follows from the hypothesis
1. Apply the hypothesis to A. This gives a null-measurable set E with vol(E) > 0 that contains no affine copy of A.
2. Take a measurable subset E₀ ⊆ E that is almost everywhere equal to E. Then vol(E₀) = vol(E) > 0, and E₀ still contains no affine copy of A, because it is a subset of E.
3. Lebesgue density (Mathlib's Besicovitch differentiation theorem). Almost every point of E₀ is a density point, and since vol(E₀) > 0 such a point x exists. At x, vol(E₀ ∩ [x−r, x+r]) / vol([x−r, x+r]) → 1 as r → 0⁺.
4. Because ofReal(1−ε) < 1, we can pick r > 0 with vol(E₀ ∩ B) / vol(B) > 1 − ε, where B = [x−r, x+r].
5. Rescale using φ(y) = (x−r) + 2r·y, which maps [0,1] onto B, and set F = φ⁻¹(E₀ ∩ B).
   - F is measurable, because φ is measurable.
   - F ⊆ [0,1], because φ(y) ∈ B forces 0 ≤ y ≤ 1.
   - vol(F) = (2r)⁻¹·vol(E₀ ∩ B) = vol(E₀ ∩ B) / vol(B) > 1 − ε. This uses invariance under translation and the scaling rule for multiplication.
6. An affine copy of an affine copy is an affine copy. If x' + tA ⊆ F, then (x − r + 2r x') + (2rt)A ⊆ E₀ ⊆ E, and 2rt ≠ 0. That contradicts step 1.

## Why the hypothesis is needed
The result implies the hypothesis: take ε = 1/2, and the set F is measurable, has positive measure and avoids every copy of A. This is proved below as `reverse`. So the result is equivalent to the Erdős similarity conjecture, which is open. A proof of the result without the hypothesis would settle the conjecture. The hypothesis provides the only source of avoiding sets. Lebesgue density and the affine invariance of the avoidance property then turn any such set into one of nearly full measure in [0,1].

```lean
/-- `E` contains no affine copy `x + t A` with `t ≠ 0`. -/
def AvoidsAffineCopies (A E : Set ℝ) : Prop :=
  ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t A ⊆ E)

/-- Every infinite set of reals is avoided by measurable subsets of `[0,1]`
of measure arbitrarily close to `1`. -/
def Result : Prop :=
  ∀ A : Set ℝ, A.Infinite → ∀ ε : ℝ, 0 < ε →
    ∃ F : Set ℝ, MeasurableSet F ∧ F ⊆ Set.Icc 0 1 ∧
      ENNReal.ofReal (1 - ε) < (MeasureTheory.volume : MeasureTheory.Measure ℝ) F ∧
      AvoidsAffineCopies A F
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English text says what Result says. "Borel measurable" fits Mathlib's `MeasurableSet` on ℝ, which uses the Borel σ-algebra. F ⊆ [0,1], vol(F) > 1−ε written as `ofReal(1−ε) < volume F`, and avoidance for every x and every t ≠ 0 all match. Nothing extra is claimed. Note that ε ≥ 1 makes the statement trivial, which is harmless.
- **FROM_WILD.** Result is just the conjecture restated. The derivation (a density point, then rescaling, then noting that an affine copy of an affine copy is still an affine copy) is the standard folklore normalization of Erdős's problem. The write-up proves the reverse direction itself (`reverse`, with ε = 1/2), so Hypothesis ⇔ Result. The hypothesis is used whole, but all the result adds is routine Lebesgue density and the affine invariance of avoidance. It is a reformulation of the open problem, not a consequence of it. That fails the "restatement" test.
- **NOVELTY.** "Positive measure" and "measure arbitrarily close to 1 in an interval" are routinely treated as interchangeable in this literature. Two examples:
  - Kolountzakis's almost-everywhere result is stated as "E ⊆ [0,1] with measure arbitrarily close to 1".
  - Jiang–Xi state their results for null sequences in the form "for every 0 < η < 1 there is a compact subset of [0,1] with measure > 1−η avoiding every copy". This is exactly the shape of Result, and they use it as the target form of the conjecture.
  
  Caveat: my one search found no paper that states this exact equivalence as a numbered lemma. I am counting it as KNOWN because it is a folklore normalization, not because I found a quotable source for it.
- **Verdict.** Not worth keeping. It is an equivalent, renormalized form of Hypothesis 57 and has no independent content.

Sources:
- [Fifty years of the Erdős similarity conjecture (arXiv 2412.11062)](https://export.arxiv.org/pdf/2412.11062)
- [Large sets avoiding affine copies of infinite sequences (arXiv 2204.12720)](https://arxiv.org/pdf/2204.12720)
- [Large sets avoiding infinite arithmetic/geometric progressions (arXiv 2210.09284)](https://arxiv.org/pdf/2210.09284)
- [MathWorld: Erdős Similarity Conjecture](https://mathworld.wolfram.com/ErdosSimilarityConjecture.html)
