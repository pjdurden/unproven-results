# Under linear independence, a rational ratio of imaginary parts of two nontrivial zeta zeros can only be ±1

- Hypothesis: #5 Linear independence of zeta zeros ([file](../../hypotheses/005-linear-independence-of-zeta-zeros.md), [Lean](../../formal/H005.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [005-under-linear-independence-a-rational-ratio-of-imaginary-part-try1.lean](005-under-linear-independence-a-rational-ratio-of-imaginary-part-try1.lean)

## Result
Take two zeros s and t of the Riemann zeta function in the critical strip 0 < Re < 1, both with nonzero imaginary part. If Im s / Im t is a rational number q, then q = 1 or q = -1. So apart from the trivial matches Im s = ±Im t, the imaginary parts of nontrivial zeros are never rational multiples of each other. This also covers zeros below the real axis, not only the positive ordinates the hypothesis talks about.

## How it follows from the hypothesis
1. **Reflection (`reflect_zero`).** If s is a zero in the strip, then so is 1 - s. Mathlib's functional equation `riemannZeta_one_sub` writes ζ(1 - s) as a product whose last factor is ζ(s). Its side conditions are s ≠ -n for every natural n and s ≠ 1. Both hold because 0 < Re s < 1. Also 0 < Re(1 - s) < 1.
2. **Every zero gives an ordinate (`abs_im_mem`).** For a zero s in the strip with Im s ≠ 0, the number |Im s| belongs to `zetaZeroOrdinates`. If Im s > 0, s itself is the witness. If Im s < 0, the reflected zero 1 - s from step 1 is the witness, because Im(1 - s) = -Im s = |Im s|.
3. **No rational relation between distinct ordinates (`no_rational_relation`).** Let a ≠ b be ordinates with a = c·b for a rational c. Put coefficient 1 on a and -c on b. This ℚ-linear combination sums to 0 (`linearIndependent_iff'` with `Finset.sum_pair`). The hypothesis then forces the coefficient 1 to be 0, which is false.
4. **Main argument.** Suppose Im s = q·Im t. Taking absolute values gives |Im s| = |q|·|Im t|.
   - If |Im s| ≠ |Im t|, these are two distinct ordinates (step 2) with a rational relation between them. Step 3 rules this out.
   - If |Im s| = |Im t|, cancelling the nonzero |Im t| gives |q| = 1, so q = 1 or q = -1.

## Why the hypothesis is needed
No unconditional result says the ordinates of zeta zeros avoid rational relations. Without the hypothesis, two zeros could have heights in ratio 2, for example. Neither the functional equation, nor Mathlib, nor the known theory rules that out. In the case |Im s| ≠ |Im t|, the hypothesis is the only source of the contradiction. The functional equation adds something the hypothesis does not say by itself: it ties zeros with negative imaginary part to positive ordinates, so the conclusion holds for every nontrivial zero off the real axis.

```lean
/-- A zero of the Riemann zeta function in the open critical strip. -/
def IsNontrivialZero (s : ℂ) : Prop :=
  0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0

/-- If the imaginary parts of two nontrivial zeros (both off the real axis) have rational
ratio `q`, then `q = 1` or `q = -1`. -/
def Result : Prop :=
  ∀ s t : ℂ, IsNontrivialZero s → IsNontrivialZero t → s.im ≠ 0 → t.im ≠ 0 →
    ∀ q : ℚ, s.im = (q : ℝ) * t.im → q = 1 ∨ q = -1
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim says the same thing as `Result`. For nontrivial zeros s and t in the open strip with Im s ≠ 0 and Im t ≠ 0, if Im s = q·Im t with q rational, then q = ±1. The remark that zeros below the real axis are covered is part of the Lean statement too, so nothing extra is claimed.
- **FROM_WILD.** The proof only uses the hypothesis for a two-element linear relation, 1·a − c·b = 0 with a ≠ b. "No two distinct ordinates have a rational ratio" is the weakest possible instance of linear independence (LI), so this is a special case of the hypothesis restated. The only extra step is the reflection s ↦ 1−s, which moves zeros with negative imaginary part onto positive ordinates. That is a routine use of the functional equation and adds nothing to the content. Nothing here comes close to what LI is actually used for: Ingham's unboundedness of M(x)/√x, or the Rubinstein–Sarnak limiting distributions. The hypothesis is used in a trivial, instantiated way.
- **NOVELTY.** This consequence is folklore. Any rational relation between two ordinates is a two-term dependence, which LI rules out by definition. Papers on LI say this directly, e.g. that a nonzero rational multiple of an ordinate is never another ordinate (arXiv 1109.1788, 1208.2684). Numerical checks for "no such relations" among the first ordinates also take it as the basic instance (e.g. arXiv 2311.04860). The search I ran: "linear independence hypothesis zeta zeros ordinates rational ratio γ/γ' not rational consequence". This isn't worth keeping as a result.

Sources:
- [arXiv 1109.1788 – Nonzero values of Dirichlet L-functions in vertical arithmetic progressions](https://arxiv.org/pdf/1109.1788)
- [arXiv 1208.2684 – The Riemann zeta function on vertical arithmetic progressions](https://arxiv.org/pdf/1208.2684)
- [arXiv 2311.04860 – An effective Linear Independence conjecture for the zeros of the Riemann zeta function](https://arxiv.org/pdf/2311.04860)
- [arXiv 1209.3843 (hypothesis source)](https://arxiv.org/pdf/1209.3843)
