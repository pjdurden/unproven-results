# Under the hypothesis, any (3^m - 1)/2 nonzero reals split into m sum-free classes

- Hypothesis: #63 Lonely runner conjecture ([file](../../hypotheses/063-lonely-runner-conjecture.md), [Lean](../../formal/H063.lean))
- Date: 2026-11-25
- Status: REJECTED
- Lean: [063-under-the-hypothesis-any-3-m-1-2-nonzero-reals-split-into-m-try2.lean](063-under-the-hypothesis-any-3-m-1-2-nonzero-reals-split-into-m-try2.lean)

## Result
Call a set of reals m-Schur-colorable if it can be coloured with m colours so that no x + y = z (x = y allowed) inside the set is monochromatic.

1. **Transfer.** If the real interval [1, X) is m-Schur-colorable, then every finite set A of nonzero reals with |A| + 1 < 3X is (m+1)-Schur-colorable.
2. **Explicit bound.** Every set of at most (3^m - 1)/2 nonzero reals splits into m sum-free classes. The sizes are 1, 4, 13, 40, ...

Schur's classical lower-bound construction gives (2) for the set {1, ..., (3^m - 1)/2}. Here it holds for arbitrary sets of that size, with no arithmetic structure. For m = 1, 2, 3 the sizes 1, 4, 13 are the Schur numbers, so they cannot be improved.

## How it follows from the hypothesis
1. Apply the hypothesis to runners with speeds A ∪ {0}, taking the stationary runner as the lonely one. This gives t such that every s(a) = ta - round(ta) has |s(a)| ≥ 1/(|A|+1) (`lonely`).
2. If x + y = z, then s(x) + s(y) - s(z) is an integer.
3. One new colour goes to all a with s(a) outside [-1/3, 1/3). This class is sum-free (`mid`).
4. For the remaining a, if x + y = z then the integer in step 2 lies strictly between -1 and 1. So it is 0, and the circle relation becomes an exact real relation s(x) + s(y) = s(z).
5. Taking absolute values, one of |s(x)|, |s(y)|, |s(z)| is the sum of the other two (`abs_tri`). Rescaling by |A|+1 puts these numbers in [1, X), since |A|+1 < 3X. A sum-free colouring of [1, X) therefore pulls back, which proves (1).
6. Separately, a colouring of [1, X) with m colours extends to [1, 3X-1) with m+1 colours (`triple`). Hence [1, (3^m+1)/2) is m-Schur-colorable (`interval`).
7. Combining steps 5 and 6 gives (2).

## Why the hypothesis is needed
The argument needs one dilation that pushes all of A outside the arc of radius 1/(|A|+1) around 0. Plain averaging only clears radius about 1/(2|A|), which halves the admissible size of A in the transfer principle. Greedily extracting sum-free subsets of density 1/3 does worse: for 13 elements it guarantees removal of only 5, then 3, leaving 5 elements for the third colour. The first case of (2) not covered by small m is 13 arbitrary speeds, i.e. 14 runners, beyond the 13 recorded as known. The conclusion contains no dilations, circles or distances, only sum-free colourings, and I see no way to recover the conjecture from it. These remarks are not formalized.

```lean
/-- `S` can be coloured with `m` colours with no monochromatic solution of `x + y = z`
inside `S` (the case `x = y` is included). -/
def SchurColorable (m : ℕ) (S : Set ℝ) : Prop :=
  ∃ c : ℝ → ℕ, (∀ x ∈ S, c x < m) ∧
    ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + y = z → ¬ (c x = c y ∧ c y = c z)

/-- Transfer: a sum-free `m`-colouring of the real interval `[1, X)` yields a sum-free
`(m+1)`-colouring of every set of fewer than `3 X - 1` nonzero reals. In particular any
`(3 ^ m - 1) / 2` nonzero reals split into `m` sum-free classes. -/
def Result : Prop :=
  (∀ (m : ℕ) (X : ℝ), SchurColorable m (Set.Ico 1 X) →
    ∀ A : Finset ℝ, (0 : ℝ) ∉ A → (A.card : ℝ) + 1 < 3 * X →
      SchurColorable (m + 1) (A : Set ℝ)) ∧
  (∀ (m : ℕ) (A : Finset ℝ), (0 : ℝ) ∉ A → 2 * A.card + 1 ≤ 3 ^ m →
    SchurColorable m (A : Set ℝ))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**MATCH.** Claims (1) and (2) agree with the two conjuncts of `Result`, including the m+1 colours, the strict bound |A|+1 < 3X, nonzero reals, and x = y allowed. The headline says "any (3^m-1)/2", while Lean proves "at most", which is equivalent in strength. The sharpness remark for m = 1, 2, 3 and the comparison with Schur are commentary. They are not in `Result`, though the sharpness remark is true because S(1), S(2), S(3) = 1, 4, 13.

**FROM_WILD.** The headline, claim (2), holds unconditionally for all sufficiently large m. The conjecture buys only a factor of 2 in |A|, and known Schur-number lower bounds beat 3^m by an exponential factor. The argument:

- **(a) Integers to a real interval.** Take a sum-free k-colouring of {1..N}.
  - Give x in [2/3, N+2/3) the colour of its nearest integer when its signed fractional part lies in [-1/3, 1/3).
  - Give x a new colour when its fractional part lies in [1/3, 2/3).
  - If x+y = z within an old class, round(x)+round(y)-round(z) is an integer of absolute value < 1, so it is 0. That gives a monochromatic integer solution, a contradiction.
  - The new class is sum-free mod 1.
  - Rescaling by 3/2, [1, 1.5N+1) is (k+1)-Schur-colorable.
- **(b) Dilation by plain averaging.** For |A| < 1.5X, some t has every ||ta|| ≥ 1/(3X), because the bad set has density at most 2|A|/(3X) < 1. Steps 3–5 of the submission then give an (m+1)-colouring of A when [1, X) is m-colourable. No lonely runner input is needed.
- **(c) Combine.** Every set of fewer than 1.5(1.5·S(m-2)+1) nonzero reals is m-colourable. Since S(n+5) ≥ 380·S(n)+148 (arXiv 2112.03175), S(m) grows at least like 3.28^m. The older S(6) ≥ 536 with Abbott–Hanson products already gives about 1073^{m/6} ≈ 3.199^m. So 2.25·S(m-2) exceeds (3^m-1)/2 for all large m, in fact by an exponentially growing factor.

The claim that averaging is insufficient because it "halves the admissible size" is therefore wrong for (2) outside finitely many m. In the large-m range the stated (3^m-1)/2 is far below what is provable unconditionally. The conjecture could matter for (2) only at finitely many small m, i.e. finitely many sizes.

Claim (1) is different. I have no unconditional proof for 1.5X ≤ |A| < 3X-1, so it may really use the sharp constant. It is at most a factor-2 improvement in a transfer lemma over averaging. I also have no proof that the sharp constant is needed there. Under the "if unsure, NO" rule, and with the headline consequence unconditional for almost all m, the answer is NO.

I did not check whether the small cases, such as 13 reals in 3 classes, are provable by other means. A bound that weakens as m grows suggests the 3^m form was not the right target. A version using the best Schur growth would be stronger, and it would need the conjecture only for a constant factor.

**NOVELTY.** Three searches covered partitioning arbitrary n-element sets into sum-free classes (with and without lonely runner) and Schur-number lower bounds. I read only search results and summaries, not the full papers. I found no statement of the transfer or of a lonely runner to Schur-colouring link. The ingredients (Erdős dilation with middle third, Schur tripling, Abbott–Hanson templates) are standard.

Sources:
- [New lower bounds for Schur and weak Schur numbers](https://arxiv.org/pdf/2112.03175)
- [Symmetric Sum-Free Partitions and Lower Bounds for Schur Numbers](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v7i1r32)
- [An Improved Lower Bound for S(7)](https://arxiv.org/pdf/2107.03560)
- [S(6) ≥ 537 preprint](https://arxiv.org/pdf/2610.31362)
- [MathWorld: Schur Number](https://mathworld.wolfram.com/SchurNumber.html)
- [MathWorld: Schur's Problem](https://mathworld.wolfram.com/SchursProblem.html)
- [On the largest sum-free subset problem in the integers](https://arxiv.org/pdf/2207.14210)
