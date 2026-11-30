# Under the Erdős similarity conjecture, sets avoiding every affine copy of A can fill almost all of [0,1]

- Hypothesis: #57 Erdos similarity conjecture ([file](../../hypotheses/057-erdos-similarity-conjecture.md), [Lean](../../formal/H057.lean))
- Date: 2026-11-30
- Status: REJECTED
- Lean: [057-under-the-erd-s-similarity-conjecture-sets-avoiding-every-af-try2.lean](057-under-the-erd-s-similarity-conjecture-sets-avoiding-every-af-try2.lean)

## Result
Assume the Erdős similarity conjecture. Let A be any infinite set of reals and let ε > 0. Then there is a measurable set E ⊆ [0,1] with measure greater than 1 − ε that contains no affine copy x + tA with t ≠ 0.

The conjecture only gives an avoiding set of some small positive measure. This result is much stronger: the avoiding set can cover almost all of the unit interval. Removing an arbitrarily small amount of measure from [0,1] is enough to meet every copy of A.

## How it follows from the hypothesis
1. Apply the hypothesis to A. This gives a null-measurable set E₀ of positive measure that contains no copy x + tA with t ≠ 0.
2. Inside E₀, take a measurable set E₁ that equals E₀ almost everywhere. E₁ has the same positive measure. Since E₁ ⊆ E₀, it also contains no copy of A.
3. Apply the Lebesgue density theorem (Besicovitch version) to E₁. At almost every point, the density of E₁ tends to the indicator of E₁. At a point of E₁ that limit is 1. Since E₁ has positive measure, some x ∈ E₁ is such a density point.
4. Since 1 − ε < 1, there is a radius r > 0 with vol(E₁ ∩ [x−r, x+r]) / (2r) > 1 − ε.
5. Let g(u) = (x − r) + 2r·u. This maps [0,1] onto [x−r, x+r]. Set E = [0,1] ∩ g⁻¹(E₁) = g⁻¹(E₁ ∩ [x−r, x+r]). Lebesgue measure is translation invariant, and taking the preimage under multiplication by 2r scales measure by (2r)⁻¹. So vol E = vol(E₁ ∩ [x−r, x+r]) / (2r) > 1 − ε.
6. Avoidance carries over to E. Suppose y + sA ⊆ E with s ≠ 0. Applying g gives (x − r + 2r·y) + (2r·s)A ⊆ E₁. This is a copy of A with nonzero ratio 2r·s, which contradicts step 2.

## Why the hypothesis is needed
Taking ε = 1 in the Result gives an avoiding set of positive measure, which is the conjecture again (see `reverse`). So the Result is equivalent to the open conjecture. It cannot be proved without the conjecture unless the conjecture itself is settled, and the conjecture is still open even for A = {2⁻ⁿ}.

The hypothesis supplies only one avoiding set of some positive measure, which may be tiny. The added content is that avoidance survives affine rescaling and passing to subsets. Combined with the density theorem, this turns any positive-measure avoiding set into one that fills almost all of [0,1].

```lean
/-- For every infinite set `A` of reals and every `ε > 0` there is a measurable subset of
`[0,1]` of measure greater than `1 - ε` containing no affine copy `x + t A` with `t ≠ 0`. -/
def Result : Prop :=
  ∀ A : Set ℝ, A.Infinite → ∀ ε : ℝ, 0 < ε →
    ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Icc (0:ℝ) 1 ∧
      ENNReal.ofReal (1 - ε) < (MeasureTheory.volume : MeasureTheory.Measure ℝ) E ∧
      ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t A ⊆ E)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches the Result. Both say: for every infinite A and every ε > 0, there is a measurable E ⊆ [0,1] with measure greater than 1 − ε that contains no copy x + tA with t ≠ 0. One sentence is loose: "Removing an arbitrarily small amount of measure from [0,1] is enough to meet every copy of A." Since E ⊆ [0,1], the removed part only hits copies that lie inside [0,1], so the sentence means "copies within [0,1]". It is a paraphrase, not an extra claim.
- **From the wild part.** The Result is just the conjecture restated. The writeup admits this: setting ε = 1 gives back the Hypothesis (`reverse`). The proof from the Hypothesis to the Result is a standard argument. It takes a Lebesgue density point and blows up a small interval around it by an affine map, which works because the property "contains no affine copy of A" is unchanged by affine maps and by passing to subsets. The hypothesis is used once, as a black box. All the work is a routine change of form, with no new consequence of the conjecture. This is the "restatement" case, so the answer is NO.
- **Novelty.** It is standard that "some set of positive measure avoids A" can be upgraded to "a set of measure close to 1 inside an interval avoids A." Density-point arguments are routine in this area. Feng–Lai–Xiong build sets with 0 as a density point. Jung–Lai–Mooroogen define "Erdős points" of a compact set K: points x where every copy x + tA leaves K. MathWorld reports a 2026 result of Jiang–Xi stated in exactly the "measure > 1 − η in [0,1]" form for sequences with liminf a_{n+1}/a_n > 0. I saw that only in MathWorld's summary and did not open the paper (arXiv 2610.11449). The survey 2412.11062 gives the equivalent formulations. This is folklore and not worth keeping.
- **Search run:** "Erdős similarity conjecture equivalent formulation measure arbitrarily close to 1 Lebesgue density point avoiding set".

Sources:
- [Fifty years of the Erdős similarity conjecture (arXiv 2412.11062)](https://arxiv.org/pdf/2412.11062)
- [ar5iv version](https://ar5iv.labs.arxiv.org/html/2412.11062)
- [MathWorld: Erdős Similarity Conjecture](https://mathworld.wolfram.com/ErdosSimilarityConjecture.html)
- [On the Erdős similarity problem (arXiv 1512.05607)](https://arxiv.org/pdf/1512.05607)
- [Erdős similarity problem via bi-Lipschitz embedding (arXiv 2312.01319)](https://arxiv.org/pdf/2312.01319)
