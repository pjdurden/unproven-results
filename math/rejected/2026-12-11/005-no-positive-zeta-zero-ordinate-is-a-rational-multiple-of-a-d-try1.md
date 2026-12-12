# No positive zeta-zero ordinate is a rational multiple of a different one

- Hypothesis: #5 Linear independence of zeta zeros ([file](../../hypotheses/005-linear-independence-of-zeta-zeros.md), [Lean](../../formal/H005.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [005-no-positive-zeta-zero-ordinate-is-a-rational-multiple-of-a-d-try1.lean](005-no-positive-zeta-zero-ordinate-is-a-rational-multiple-of-a-d-try1.lean)

## Result
Take two nontrivial zeros s and t of the Riemann zeta function, both in the critical strip 0 < Re < 1, with Im s > 0 and Im t > 0. If Im t = q · Im s for some rational q, then q = 1. So two different positive ordinates never stand in a rational ratio. One consequence is that at most one positive ordinate can be a rational number.

## How it follows from the hypothesis
1. Im s and Im t both belong to `zetaZeroOrdinates`, so each gives an index a and b of the family. Their underlying real numbers are Im s and Im t.
2. Assume q ≠ 1. Then a ≠ b. If a = b, then Im s = Im t, which gives q · Im s = 1 · Im s. Cancelling Im s > 0 gives q = 1, a contradiction.
3. Write linear independence in its finite-sum form. Use the finite set {a, b} with coefficient q on a and coefficient -1 on b.
4. Because a ≠ b, the sum has exactly two terms: q · Im s + (-1) · Im t. By the assumed relation this equals q · Im s - q · Im s = 0.
5. Linear independence then forces every coefficient to be zero, including the coefficient -1 on b. Since -1 ≠ 0, this is a contradiction, so q = 1.

## Why the hypothesis is needed
Mathlib knows nothing about where zeta zeros lie, and the statement is a real arithmetic constraint on the zeros that nobody has proved. Without independence nothing rules out, say, a zero at height γ together with one at height 2γ. Two positive real numbers with a rational ratio other than 1 are a nontrivial ℚ-linear relation, and that is exactly what the hypothesis forbids. The proof uses that, through the two-element finite-sum form of linear independence.

```lean
/-- No positive ordinate of a nontrivial zeta zero is a rational multiple, other than
itself, of another positive ordinate. -/
def Result : Prop :=
  ∀ s t : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → 0 < s.im →
    0 < t.re → t.re < 1 → riemannZeta t = 0 → 0 < t.im →
    ∀ q : ℚ, t.im = (q : ℝ) * s.im → q = 1
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The headline claim, "no positive ordinate is a rational multiple of a different one", says the same thing as `Result`: if two zeros in the critical strip with positive imaginary parts satisfy Im t = q·Im s for a rational q, then q = 1. The case s = t is handled correctly. The English also says "at most one positive ordinate can be rational". `Result` does not state that, but it follows in one line, since two rational ordinates would have a rational ratio other than 1. It is offered as a consequence rather than as the result, so I don't count it as overclaiming.
- **From the wild part: no.** `Result` is just the two-term case of the hypothesis. Linear independence over ℚ rules out every nontrivial relation c₁γ₁ + … + cₙγₙ = 0, and `Result` rules out only q·γ_a − γ_b = 0. The proof plugs the coefficients (q, −1) into the finite-sum definition and does nothing else. The hypothesis is used heavily, but only as a direct special case, and that counts as NO under the rules. No extra mathematics is involved, and nothing about zeta or the zeros is used beyond belonging to the index set. The same argument works for any linearly independent family of positive reals.
- **Novelty.** "LI forbids rational relations among the γ's, including rational ratios" is the standard textbook reading of the conjecture, so nobody states it as a separate result. The literature lists less obvious consequences, such as the ordinates not lying in an arithmetic progression (arXiv 1208.2684) and results on rational shifts (arXiv 2405.11084). The rational-ratio statement is weaker than both and follows straight from the definition.
- **Verdict.** Not worth keeping. It restates the hypothesis's definition for n = 2 and has nothing to do with Ingham, Mertens, or any analytic content.
- Search: "linear independence hypothesis zeta zeros ordinates rational ratio consequence"

Sources:
- [arXiv 1209.3843 (cited source)](https://arxiv.org/pdf/1209.3843)
- [Shifting the ordinates of zeros of the Riemann zeta function, arXiv 2405.11084](https://arxiv.org/pdf/2405.11084)
- [The Riemann zeta function on vertical arithmetic progressions, arXiv 1208.2684](https://arxiv.org/pdf/1208.2684)
- [An effective Linear Independence conjecture for the zeros of the Riemann zeta function, arXiv 2311.04860](https://arxiv.org/pdf/2311.04860)
- [Martin, Toronto slides on LI](https://personal.math.ubc.ca/~gerg/slides/Toronto-7Oct11.pdf)
