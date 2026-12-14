# Any finite family of infinite sets can be avoided by one set of positive measure

- Hypothesis: #57 Erdos similarity conjecture ([file](../../hypotheses/057-erdos-similarity-conjecture.md), [Lean](../../formal/H057.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [057-any-finite-family-of-infinite-sets-can-be-avoided-by-one-set-try1.lean](057-any-finite-family-of-infinite-sets-can-be-avoided-by-one-set-try1.lean)

## Result
Take any finite list A₁, ..., Aₙ of infinite sets of reals. There is one Borel measurable set E ⊆ ℝ of positive Lebesgue measure that contains no affine copy x + t·Aᵢ (t ≠ 0) of any of the Aᵢ.

The hypothesis handles one pattern at a time. The result says one set can dodge finitely many unrelated patterns at once, for example a fast-decaying sequence, a slowly decaying one and an unbounded set.

## How it follows from the hypothesis
1. **Making the set measurable.** The hypothesis gives a null-measurable avoiding set E for a single infinite A. Take a measurable subset S ⊆ E that agrees with E almost everywhere. S has the same positive measure, and it still avoids every copy of A because it sits inside E (`measurable_avoider`).
2. **Shrinking and shifting keep avoidance.** Any subset of an avoiding set is avoiding. If F avoids every copy of B, then so does the shifted set F − y = {z : z + y ∈ F}. The reason is that x + tB ⊆ F − y would give (x + y) + tB ⊆ F (`avoid_preimage_add`).
3. **Two positive-measure sets overlap after a shift.** For measurable E and F of positive measure, there is a y with vol(E ∩ (F − y)) > 0. Consider the integral of 1_E(x)·1_F(x + y) over x and y.
   - Integrating in y first, translation invariance gives vol(E)·vol(F), which is nonzero.
   - By Tonelli's theorem, the integral in the other order is the integral over y of vol(E ∩ (F − y)).
   - So that integrand cannot vanish for every y (`exists_shift_inter_pos`).
4. **Induction on the list.**
   - An empty list is handled by E = ℝ.
   - For a list A :: L, take E avoiding all of L (induction hypothesis) and F avoiding A (step 1).
   - Step 3 gives a y such that E ∩ (F − y) has positive measure. By step 2 this set avoids all of L and also avoids A.

## Why the hypothesis is needed
A list with one entry turns the Result back into the hypothesis (`reverse`), so the Result is exactly as strong. Proving it outright would settle the Erdős similarity conjecture. Steps 2 to 4 are unconditional measure theory. The only source of avoiding sets is the hypothesis.

```lean
/-- Any finite list of infinite sets of reals can be avoided simultaneously:
one measurable set of positive Lebesgue measure contains no affine copy
`x + t A` (`t ≠ 0`) of any set `A` in the list. -/
def Result : Prop :=
  ∀ L : List (Set ℝ), (∀ A ∈ L, A.Infinite) →
    ∃ E : Set ℝ, MeasurableSet E ∧ 0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ) E ∧
      ∀ A ∈ L, ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t A ⊆ E)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH.** The English claim and the Lean `Result` say the same thing. In Mathlib, `MeasurableSet` on ℝ means Borel measurable, so "Borel measurable set E" matches the Lean. The empty-list case (E = ℝ) is harmless.
- **FROM_WILD.** The Result is just the hypothesis restated with a routine add-on. The proof itself says a one-element list gives back the Hypothesis, so the two are exactly as strong as each other. All the real difficulty is in the open conjecture. What the proof adds on top (picking a measurable version of a null-measurable set, shifting, a Fubini/Steinhaus argument that two positive-measure sets overlap in positive measure after some translation, and induction) is textbook measure theory. Turning "every A has an avoiding set" into "finitely many A's have one shared avoiding set" is a standard closure property under finite intersection. It says nothing new about the conjecture. A hostile referee would call it a trivial corollary of the hypothesis. It is not worth keeping as a separate result.
- **Point in its favour.** Steps 2 to 4 are correct and unconditional. If we ever want "the set of non-universal patterns is closed under finite families", this lemma could be kept as a helper. It is not a headline result.
- **NOVELTY.** One web search ("Erdős similarity problem finitely many sets simultaneously non-universal positive measure…") found no paper stating this exact simultaneous-avoidance claim. It did find the related literature: Bourgain's result that triple sumsets S₀+S₁+S₂ are not universal, the 2026 geometric-summand paper, and the OpenAI geometric-case exposition. That exposition notes that its avoiding set E depends on the ratio, so it does not claim one set avoids several patterns at once. This statement is probably folklore that nobody has written down, rather than something new.

Sources:
- [Fifty years of the Erdős similarity conjecture (arXiv 2412.11062)](https://arxiv.org/html/2412.11062v2)
- [On the Erdős similarity problem (arXiv 1512.05607)](https://ar5iv.labs.arxiv.org/html/1512.05607)
- [The Erdős Similarity Conjecture for Two-Fold Sumsets with a Geometric Summand (arXiv 2607.03584)](https://arxiv.org/pdf/2607.03584)
- [The geometric case of the Erdős Similarity Conjecture: a human exposition of the OpenAI proof (arXiv 2611.02454)](https://arxiv.org/pdf/2611.02454)
- [Sets of full measure avoiding Cantor sets (arXiv 2209.10823)](https://arxiv.org/pdf/2209.10823)
