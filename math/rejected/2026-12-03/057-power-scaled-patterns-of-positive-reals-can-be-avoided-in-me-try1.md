# Power-scaled patterns of positive reals can be avoided in measure

- Hypothesis: #57 Erdos similarity conjecture ([file](../../hypotheses/057-erdos-similarity-conjecture.md), [Lean](../../formal/H057.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [057-power-scaled-patterns-of-positive-reals-can-be-avoided-in-me-try1.lean](057-power-scaled-patterns-of-positive-reals-can-be-avoided-in-me-try1.lean)

## Result
Take any infinite set A of positive reals. There is a Borel set F ⊆ (0, ∞) of positive Lebesgue measure that contains no set of the form
c · A^t = { c · a^t : a ∈ A }
for any c > 0 and any real t ≠ 0. These patterns are nonlinear because the power map a ↦ a^t distorts them as well as rescaling them. For example, F avoids every set { c · q^{t·2^{-n}} : n ∈ ℕ } with q > 1, c > 0 and t ≠ 0.

## How it follows from the hypothesis
1. The logarithm is injective on (0, ∞), so B = log(A) is an infinite set of reals.
2. Apply the hypothesis to B. This gives a null-measurable set E of positive measure that contains no affine copy log c + t·B with t ≠ 0.
3. Replace E with a measurable subset E' ⊆ E that is almost everywhere equal to E. E' has the same positive measure and still contains no affine copy of B.
4. Set F = exp(E'). F is measurable because exp is continuous and injective. F lies in (0, ∞).
5. F has positive measure. Suppose instead that F were null. The logarithm is differentiable on F ⊆ {0}ᶜ, and a differentiable map sends null sets to null sets, so log(F) would be null. But E' ⊆ log(F), which would make E' null. This is a contradiction.
6. Suppose c · A^t ⊆ F with c > 0 and t ≠ 0. Take a ∈ A. Then c·a^t = exp(y) for some y ∈ E', and y = log(c·a^t) = log c + t·log a. So the affine copy log c + t·B lies in E' ⊆ E, which contradicts step 2.

## Why the hypothesis is needed
Taking logarithms turns the Result into the hypothesis. Write A = exp(B) for an arbitrary infinite set B of reals. Then a power-scaled copy c·A^t corresponds exactly to the affine copy log c + t·B, and the set F corresponds to the set log(F) of positive measure. So the Result for A gives the hypothesis for B. Take B = {2^{-n}} as a concrete case. Proving the Result for A = { q^{2^{-n}} } would then settle the Erdos similarity problem for the geometric sequence, and that problem is open. So the Result cannot be proved without the hypothesis unless the conjecture itself is settled.

```lean
/-- The power-scaled copy `{c * a ^ t : a ∈ A}` of a set `A`. -/
def powerCopy (c t : ℝ) (A : Set ℝ) : Set ℝ := (fun a : ℝ => c * a ^ t) '' A

/-- Every infinite set of positive reals is avoided, in the power-scaled sense, by some
measurable set of positive reals of positive Lebesgue measure. -/
def Result : Prop :=
  ∀ A : Set ℝ, A ⊆ Set.Ioi 0 → A.Infinite →
    ∃ F : Set ℝ, MeasurableSet F ∧ F ⊆ Set.Ioi 0 ∧
      0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ) F ∧
      ∀ c t : ℝ, 0 < c → t ≠ 0 → ¬ (powerCopy c t A ⊆ F)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English matches the Lean Result. In Mathlib, `MeasurableSet` on ℝ means Borel, so "Borel set" is right. The F does depend on A, but the example still holds for every q > 1 with one F. That works because q'^{s} = q^{s·log q'/log q}, so changing q is the same as rescaling t. Nothing in the English goes beyond the Result.
- **From wild:** The Result is the Hypothesis with logarithm coordinates swapped in. Taking logs turns c·A^t into log c + t·log A. Taking exp sends Lebesgue-positive sets to Lebesgue-positive sets in both directions. The submission's own "Why the hypothesis is needed" section says the two statements are equivalent. That makes the Result a restatement of the conjecture, not a consequence of it. It uses the hypothesis on its full strength, but the only content added is a standard change of variables. Its "nonlinear patterns" are just affine patterns seen after an exp diffeomorphism. That counts as a restatement or a decorative use, so the answer is NO.
- **Novelty:** Erdős-type problems are already known to be invariant under diffeomorphic changes of coordinates. The survey "Fifty years of the Erdős similarity conjecture" covers the standard reductions. A recent preprint studies the problem directly for polynomial and analytic maps, which is a more general nonlinear setting than this one. I found no paper stating this exact exp/log version, but it is a folklore-level reformulation with no new content. Query: "Erdos similarity conjecture logarithm multiplicative version power copies c a^t".
- **Verdict:** Not worth keeping.

Sources:
- [Fifty years of the Erdős similarity conjecture (arXiv 2412.11062)](https://arxiv.org/pdf/2412.11062)
- [The Erdős similarity problem for polynomials and analytic maps (arXiv 2611.19824)](https://arxiv.org/pdf/2611.19824)
- [A resolution of the Erdős similarity problem in the large (arXiv 2611.14056)](https://arxiv.org/pdf/2611.14056)
- [Erdős similarity problem via bi-Lipschitz embedding (arXiv 2312.01319)](https://arxiv.org/pdf/2312.01319)
