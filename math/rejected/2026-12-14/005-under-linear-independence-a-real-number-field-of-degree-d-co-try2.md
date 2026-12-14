# Under linear independence, a real number field of degree d contains at most d zeta-zero ordinates

- Hypothesis: #5 Linear independence of zeta zeros ([file](../../hypotheses/005-linear-independence-of-zeta-zeros.md), [Lean](../../formal/H005.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [005-under-linear-independence-a-real-number-field-of-degree-d-co-try2.lean](005-under-linear-independence-a-real-number-field-of-degree-d-co-try2.lean)

## Result
Let K be a number field inside ℝ, of degree d = [K:ℚ]. Then at most d positive ordinates of nontrivial zeros of the Riemann zeta function lie in K. Some special cases:
- At most one ordinate is rational.
- At most two ordinates lie in any real quadratic field ℚ(√m).
- Every real number field contains only finitely many ordinates.

Formally: every finite set of ordinates contained in K has at most finrank ℚ K elements.

## How it follows from the hypothesis
1. Fix a finite-dimensional intermediate field K of ℝ/ℚ and a finite set F of reals. Every element of F is an ordinate and lies in K.
2. The map g sending F into the set of all ordinates is injective. Composing the linearly independent family of all ordinates with g gives a ℚ-linearly independent family indexed by F.
3. Every element of F lies in K, so the family has a version v that takes values in K. Composing v with the inclusion map K → ℝ, which is ℚ-linear, gives back the family from step 2. So v ∘ incl is linearly independent, and therefore v is linearly independent as a family in the ℚ-vector space K.
4. In a finite-dimensional vector space, a linearly independent family has at most as many members as the dimension. So |F| ≤ dim_ℚ K = [K:ℚ].

## Why the hypothesis is needed
Without the hypothesis, nothing known rules out arithmetic coincidences among the ordinates. For example, it is not excluded that two ordinates are rational, or that three ordinates lie in one real quadratic field, or that a number field contains infinitely many ordinates. The result does not use any single relation. It uses every possible ℚ-linear relation among the ordinates inside K at once, through a dimension count. A dependence among any number of ordinates inside K, with any coefficients, would break the bound. The statement is also strictly weaker than the hypothesis, because it says nothing about transcendental ordinates. So it is a real consequence and not a reformulation.

```lean
/-- Any real number field `K` of degree `d` over `ℚ` contains at most `d` positive
ordinates of nontrivial zeros of the Riemann zeta function: every finite set of such
ordinates lying in `K` has at most `[K : ℚ]` elements. -/
def Result : Prop :=
  ∀ (K : IntermediateField ℚ ℝ), FiniteDimensional ℚ K →
    ∀ F : Finset ℝ, (↑F : Set ℝ) ⊆ zetaZeroOrdinates ∩ (K : Set ℝ) →
      F.card ≤ Module.finrank ℚ K
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** The English claim says exactly what Result says. Result states: for every finite-dimensional K in ℝ over ℚ, every finite set of ordinates inside K has at most [K:ℚ] elements. The special cases follow directly. K = ℚ gives at most one rational ordinate. Real quadratic fields give at most two. Every real number field holds finitely many ordinates, because a field with infinitely many would contain finite subsets of every size. The claim does not overreach. One small point: the definition of `zetaZeroOrdinates` uses zeros in the open critical strip with Im s = γ > 0. That is the standard meaning of the positive ordinates.
- **From wild: no.** Lean used the hypothesis in one trivial step. Restrict the ℚ-independent family to the ordinates that lie in K, then use the fact that an independent family in a d-dimensional ℚ-vector space has at most d elements. That makes Result a direct weakening (a special case) of LI: LI restricted to the countably many finite-dimensional subspaces, plus a basic linear algebra fact. It is not true that Result "uses every possible relation at once." That is just what linear independence restricted to a subspace means. The wild content of LI concerns relations among transcendental or unrelated ordinates, the part that drives Ingham's oscillation results and the Wintner–Montgomery limiting distributions, and Result never touches it. Result is also not known unconditionally; nobody can currently rule out two rational ordinates. But it is a corollary of LI that anyone would see immediately, not a consequence that depends on the hypothesis in any meaningful way.
- **Novelty.** I ran one search ("linear independence hypothesis zeta zeros ordinates rational number field at most consequence"). It turned up the standard LI literature (Ingham, Wintner/Montgomery, Grosswald's weakenings) and the source paper. None of it states this exact corollary, probably because it is too trivial to write down. So it is not found, but it is folklore-level.
- **Verdict: don't keep it.** Result is a decorative weakening of the hypothesis.

Sources:
- [Linear relations of zeroes of the zeta-function (arXiv 1209.3843)](https://ar5iv.labs.arxiv.org/html/1209.3843)
- [AMS abstract on LI / Grand Simplicity](https://www.ams.org/amsmtgs/2165_abstracts/1050-11-7.pdf)
- [An effective LI conjecture for zeta zeros (arXiv 2311.04860)](https://arxiv.org/pdf/2311.04860)
- [Shifting the ordinates of zeros of zeta (arXiv 2405.11084)](https://arxiv.org/pdf/2405.11084)
- [Martin, Toronto slides](https://personal.math.ubc.ca/~gerg/slides/Toronto-7Oct11.pdf)
