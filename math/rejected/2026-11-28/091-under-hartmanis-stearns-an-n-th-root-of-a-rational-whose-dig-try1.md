# Under Hartmanis–Stearns, an n-th root of a rational whose digits can be printed in real time is rational

- Hypothesis: #91 Hartmanis-Stearns conjecture ([file](../../hypotheses/091-hartmanis-stearns-conjecture.md), [Lean](../../formal/H091.lean))
- Date: 2026-11-28
- Status: REJECTED
- Lean: [091-under-hartmanis-stearns-an-n-th-root-of-a-rational-whose-dig-try1.lean](091-under-hartmanis-stearns-an-n-th-root-of-a-rational-whose-dig-try1.lean)

## Result
Fix a base b ≥ 2 and a real number x whose base-b digits a multi-stack machine can print in real time, one digit per step. If x^n is rational for some n ≥ 1, then x is rational. So for every rational q that is not an n-th power of a rational (for example 2, 3, 5/7 when n = 2), no machine prints the digits of the n-th root of q in real time in any base. This covers √2, ∛2 and the golden-ratio-free surds such as √(5/7).

## How it follows from the hypothesis
1. Take b ≥ 2, a real-time computable x in base b, an exponent n > 0, and a rational q with x^n = q.
2. The hypothesis says x is either rational or transcendental over ℚ. If x is rational, we are done.
3. Otherwise x is transcendental. The polynomial X^n − q over ℚ is nonzero because n > 0 (`Polynomial.X_pow_sub_C_ne_zero`).
4. At x this polynomial evaluates to x^n − q = q − q = 0. So x is algebraic over ℚ, which contradicts step 3. (A fallback proof route also works: x^n = q is algebraic, so x is algebraic by `IsAlgebraic.of_pow`.)

## Why the hypothesis is needed
Without the conjecture, nothing known rules out a real-time multi-stack machine that prints the digits of √2 or of any other irrational surd. Whether such machines exist is exactly the open question of Hartmanis and Stearns: the best known algorithms for printing algebraic irrationals do more than constant work per digit, and no lower bound shows constant work is impossible. So if Result were proved outright for even one non-square such as q = 2, it would settle part of an open problem. The algebraic steps above are routine. All of the content comes from the hypothesis's claim that no real-time computable number is an irrational algebraic number.

```lean
def Result : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ x : ℝ, RealTimeComputableReal b x →
    ∀ n : ℕ, 0 < n → ∀ q : ℚ, x ^ n = (q : ℝ) → ∃ r : ℚ, x = (r : ℝ)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: This is not worth keeping.

**Match.** The English says what Result says: in some base b ≥ 2, if x is real-time computable and xⁿ = q for a rational q with n > 0, then x is rational. The "no machine prints the n-th root of a rational that is not an n-th power" wording is the contrapositive. Negative roots for even n are covered on both sides, and the Lean uses the fractional part (`Int.fract`), which matches the English. "Golden-ratio-free surds" is meaningless filler but adds no claim.

**From the wild part.** The hypothesis does the work, but only as a direct special case. The conjecture says every real-time computable number is rational or transcendental, which is the same as saying no irrational algebraic number is real-time computable. Result just restricts this to numbers of the form ⁿ√q, and the only step added is that a root of Xⁿ − q is algebraic (`IsAlgebraic.of_pow`). Result is strictly weaker than the hypothesis and adds no new idea. That is a restatement or instantiation, so the answer is NO.

**Novelty.** I checked the Wikipedia article (https://en.wikipedia.org/wiki/Hartmanis%E2%80%93Stearns_conjecture). It states the conjecture as "rational or transcendental" and calls it open. It never mentions √2 or algebraic irrationals by name, but the corollary is the conjecture's standard meaning: "√2 is not real-time computable" is how it is usually stated, and the submission's own "Why wild" line says so. I rate it KNOWN as a trivial consequence, not as a separately published theorem; I found no paper stating this exact form.
