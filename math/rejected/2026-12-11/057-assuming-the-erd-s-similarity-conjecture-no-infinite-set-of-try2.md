# Assuming the Erdős similarity conjecture, no infinite set of positive reals is unavoidable under power maps

- Hypothesis: #57 Erdos similarity conjecture ([file](../../hypotheses/057-erdos-similarity-conjecture.md), [Lean](../../formal/H057.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [057-assuming-the-erd-s-similarity-conjecture-no-infinite-set-of-try2.lean](057-assuming-the-erd-s-similarity-conjecture-no-infinite-set-of-try2.lean)

## Result
Assume the Erdős similarity conjecture. Let A be any infinite set of positive reals. Then there is a Borel set F of positive Lebesgue measure with F ⊆ (0, ∞) that contains no power-similar copy

  {c · a^t : a ∈ A}, for any real c and any real t ≠ 0.

These copies include multiplicative dilations c·A (t = 1), inversions c/A (t = −1), and all power distortions a ↦ c·a^t. The hypothesis only controls affine copies, which are additive. The conclusion is multiplicative and nonlinear, so it is a different kind of statement: no infinite pattern, however it accumulates, is unavoidable under the group of power maps. The case of c below zero or equal to zero is trivial because F ⊆ (0, ∞). All the content is in the case c above zero.

## How it follows from the hypothesis
1. log is injective on (0, ∞), so B = log(A) is an infinite set of reals.
2. Apply the hypothesis to B. This gives a null-measurable set E of positive measure that contains no x + tB with t ≠ 0.
3. Shrink E to a Borel set E' ⊆ E that is a.e. equal to E. Then E' has the same positive measure and still avoids every affine copy of B.
4. Let F = log⁻¹(E') ∩ (0, ∞). This set is Borel because log is measurable, and it lies in (0, ∞).
5. F has positive measure. Every y ∈ E' equals log(exp y), and exp y lies in F, so E' ⊆ log(F). log is differentiable on (0, ∞). By Mathlib's theorem that a differentiable map sends null sets to null sets, vol F = 0 would force vol E' = 0, which is a contradiction.
6. F avoids power copies. Suppose {c·a^t : a ∈ A} ⊆ F with t ≠ 0. Then c·a^t > 0 and a^t > 0, so c > 0. For every a ∈ A, log(c·a^t) = log c + t·log a lies in E' ⊆ E. That means the affine copy log c + t·B lies inside E, which contradicts step 2.

## Why the hypothesis is needed
The conclusion is open. Run the same change of variables with exp instead of log, and the power-copy statement for every infinite A ⊆ (0, ∞) gives back the full Erdős similarity conjecture. So proving Result without the hypothesis would settle the conjecture. It is not known even for slowly decaying sequences such as A = {1 + 1/n}, or equivalently 2^(−n)-type patterns after taking logs. The only input that supplies the avoiding set is the wild claim, applied to log(A). The work in steps 3 to 6 moves that set back to the multiplicative side while keeping Borel measurability, positive measure and avoidance.

```lean
/-- The power-similar copy `{c * a ^ t : a ∈ A}` of `A`. -/
def powerCopy (c t : ℝ) (A : Set ℝ) : Set ℝ := (fun a : ℝ => c * a ^ t) '' A

/-- Every infinite set of positive reals is avoided, in all its power-similar copies
`c * A ^ t` with `t ≠ 0`, by a Borel subset of `(0, ∞)` of positive Lebesgue measure. -/
def Result : Prop :=
  ∀ A : Set ℝ, A ⊆ Set.Ioi 0 → A.Infinite →
    ∃ F : Set ℝ, MeasurableSet F ∧ F ⊆ Set.Ioi 0 ∧
      0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ) F ∧
      ∀ c t : ℝ, t ≠ 0 → ¬ (powerCopy c t A ⊆ F)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH.** The English matches Lean's `Result`. Both say that for any infinite A ⊆ (0,∞) there is a Borel F ⊆ (0,∞) (`MeasurableSet`) with vol F > 0, and F contains no {c·a^t : a ∈ A} for any real c and any t ≠ 0. The claim is no stronger than the formal statement. Two things it says are true and are not overclaims: the case c ≤ 0 is trivial, and the power copies include c·A and c/A.
- **FROM_WILD: NO. The result is just the hypothesis rewritten through log.** The map log : (0,∞) → ℝ is a diffeomorphism. It sends power maps a ↦ c·a^t (c > 0) exactly onto affine maps b ↦ log c + t·b, and it preserves both null sets and sets of positive measure in each direction. So `Result` is equivalent to `Hypothesis`, not just implied by it. The English note "Why the hypothesis is needed" says so itself: running the argument backwards with exp gives back the full conjecture. Steps 3 to 6 only move a set across this change of variables while keeping it Borel, of positive measure, and avoiding the copies. That work is routine; the result adds nothing to the conjecture. This is the "restatement" case in the criteria, so the answer is NO. The title is misleading too. "Wild consequence" is the wrong label for a reformulation that holds exactly when the conjecture does.
- **NOVELTY.** One search ("Erdős similarity conjecture multiplicative version logarithm equivalent formulation") found no source that states the power-map/multiplicative version on its own. The closest hits were the Jung–Lai–Mooroogen survey ([arXiv 2412.11062](https://arxiv.org/pdf/2412.11062)) and the Jiang–Xi work on sequences with bounded logarithmic gaps. I only read search excerpts, not the full papers. The equivalence is a one-line change of variables that experts would treat as folklore, so "NOT FOUND" means nobody has bothered to write it down, not that it is new. The result is not worth keeping.

Sources:
- [Fifty years of the Erdős similarity conjecture (arXiv 2412.11062)](https://arxiv.org/pdf/2412.11062)
- [Two-Fold Sumsets with a Geometric Summand (arXiv 2607.03584)](https://arxiv.org/pdf/2607.03584)
- [Exceptional parameters in the Erdős similarity problem (arXiv 2611.15734)](https://arxiv.org/pdf/2611.15734)
- [Erdős similarity problem for polynomials and analytic maps (arXiv 2611.19824)](https://arxiv.org/pdf/2611.19824)
- [Erdős similarity problem via bi-Lipschitz embedding (arXiv 2312.01319)](https://arxiv.org/pdf/2312.01319)
