# Hartmanis-Stearns implies that the binary number with 1s at the pentagonal places, Σ_{m≥1} 2^(-m(3m-1)/2), is transcendental

- Hypothesis: #91 Hartmanis-Stearns conjecture ([file](../../hypotheses/091-hartmanis-stearns-conjecture.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [091-hartmanis-stearns-implies-that-the-binary-number-with-1s-at-try2.lean](091-hartmanis-stearns-implies-that-the-binary-number-with-1s-at-try2.lean)

## Result
The real number

y = Σ_{m≥1} 2^(-m(3m-1)/2) = 1/2 + 1/2^5 + 1/2^12 + 1/2^22 + ...

is transcendental. Its binary digits are 1 exactly at the pentagonal places 1, 5, 12, 22, 35, ... In Lean the sum runs over k ≥ 0 with exponent (k+1)(3k+2)/2, which is m(3m-1)/2 for m = k+1.

This series is one-sided. The two-sided series Σ_{m∈ℤ} 2^(-m(3m-1)/2) is a theta value, and theta values fall under Nesterenko-type theorems. The one-sided series does not, so those theorems say nothing about y.

## How it follows from the hypothesis
1. **A real-time printer.** Take a TM2 machine with two unary stacks indexed by `Bool`. The label `p` says which stack is the current countdown, and the internal state is the digit just printed. At each step the machine pops the countdown stack.
   - If the pop succeeds, it pushes one cell onto the other stack and prints 0.
   - If the countdown stack is empty, it prints 1, pushes three extra cells onto the other stack and swaps the two roles.

   The output is 1, then 3 zeros, 1, then 6 zeros, 1, then 9 zeros, and so on. Lemmas `step_succ` and `step_one` give the two kinds of step. `reach` and `step_pc` show the machine never halts. `runZ` handles a run of zeros and `cycle` handles one whole block.
2. **Where the 1s are.** Set pe 0 = 0 and pe (k+1) = pe k + 3(k+1) + 1. By induction (`sched`), right after step pe k + 1 the machine holds 3(k+1) cells and shows 1. Inside each block it shows 0 (`inrun`), and every index falls in some block (`decomp`). So digit n is 1 exactly when n = pe k. Also 2(pe k + 1) = (k+1)(3k+2) (`pe_two`, `expo_eq`).
3. **The digits sum to y.** pe is injective, so reindexing (`Function.Injective.hasSum_iff`) gives Σ d_n/2^(n+1) = sT 0. Here sT K = Σ_k 2^-(pe(k+K)+1) is the tail starting at block K. `y_eq` shows y = sT 0. Since 0 < sT 0 ≤ 1/2 + 1/16 < 1, the fractional part of y is y itself. So y is real-time computable in base 2.
4. **Apply the hypothesis.** With b = 2, y is rational or transcendental.
5. **y is irrational.** The tails satisfy sT K = 2^-(pe K+1) + sT(K+1) (`sT_succ`), and 0 < sT K ≤ 2^-(pe K) (`sT_pos`, `sT_le`). By induction, 2^(pe K) y = z_K + 2^(pe K) sT K for some integer z_K (`sT_int`). Suppose y = q with denominator m, and take K = m. Then W = 2·2^(pe m)·num − 2m z_m − m is an integer, and it equals 2m·2^(pe m)·sT(m+1). That quantity lies strictly between 0 and 2m·2^-(3m+4) < 1, which no integer can do (`sT_irr`).
6. Steps 4 and 5 together give the result.

## Why the hypothesis is needed
The irrationality in step 5 is elementary. Transcendence is the hard part, and the standard tools do not reach it:
- **Liouville and Roth:** neither applies, because the gaps between consecutive exponents grow only like the square root of the exponent.
- **Mahler's method:** it handles exponents like 2^k (Kempner's number), but the pentagonal numbers satisfy no such functional equation.
- **Theta-function results (Nesterenko and others):** they cover the two-sided sum over m ∈ ℤ, not the one-sided sum.
- **The Adamczewski-Bugeaud criterion:** it needs a digit sequence whose subword complexity grows at most linearly. The indicator sequence of the pentagonal numbers grows faster than that, and it is not automatic.

The pentagonal places are still easy to print, since two counters suffice. The conjecture says that a real-time printable number is rational or transcendental, and that is exactly what turns the elementary irrationality proof into a transcendence proof.

Unlike Kempner's number, the transcendence of y is not part of the classical theory. I don't know of an unconditional proof, but I have not searched the literature, so treat "open" as unverified.

```lean
/-- The binary number with digit 1 exactly at the pentagonal places `m(3m-1)/2`, `m ≥ 1`
(written with `m = k + 1`): `1/2 + 1/2^5 + 1/2^12 + 1/2^22 + ...`. -/
def Result : Prop :=
  Transcendental ℚ (∑' k : ℕ, (1 / 2 : ℝ) ^ ((k + 1) * (3 * k + 2) / 2))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND

NOTES:
- **Match.** The Lean `Result` and the English claim say the same thing. The Lean exponent (k+1)(3k+2)/2 equals m(3m−1)/2 with m = k+1, so it is Σ_{m≥1} 2^{−m(3m−1)/2}. The English adds nothing beyond that. The Lean version of the hypothesis (a TM2 multi-stack machine that prints one digit per step, plus `HasSum` on the fractional part) is a fair model of real-time computability.
- **From the wild part: no.** The result is a special case of the hypothesis, which the rubric excludes. The argument builds one machine that prints one particular number (two unary counters), proves that number irrational by elementary means, and then applies the hypothesis to it. All the transcendence comes straight from the hypothesis's "rational or transcendental" conclusion for that one number, with b = 2. The conjecture is not used in any deeper way.
  - This is also the standard way people illustrate the conjecture: name a real-time printable irrational lacunary number and note that the conjecture would make it transcendental. Usually the example is Σ2^{−n²}, which is already known to be transcendental unconditionally (via Nesterenko's theta-function results).
  - Swapping in pentagonal exponents gives a number not covered by the theta results. The non-symmetric one-sided sum does not reduce to a full theta series, since the shift n ↦ c−n would need c = 1/3. That changes the target number, not the logical structure: this is still "hypothesis applied to x, plus a proof that x is irrational".
- **Is the transcendence already known?** I found no unconditional proof and no paper that states this exact result.
  - The submitter's claim that the theta results don't cover the sum checks out: the exponent's symmetry centre is 1/3, not an integer, so the sum is a "false/partial theta" value rather than a theta constant.
  - The Bailey–Borwein–Crandall–Pomerance digit-density bound doesn't settle it either. y has about √N ones among its first N binary digits, which is right at the bound for degree 2, so even quadratic irrationality isn't ruled out that way.
  - The status therefore looks open, but my search was thin and turned up only nearby literature.
- **Searches:** two extended web searches, on transcendence of the pentagonal binary series / partial and false theta values, and on one-sided Σq^{an²+bn}. Nearby literature:
  - [Many faces of the Kempner number](https://arxiv.org/pdf/1303.1685)
  - [Hecke–Mahler series transcendence](https://arxiv.org/html/2203.12901)
  - [Theta-constants algebraic independence II](https://arxiv.org/html/1603.04528)
  - [Partial theta functions I](https://arxiv.org/pdf/math/0105002)
  - [Gaussian Liouville number](https://arxiv.org/pdf/0806.1694)
  - [OEIS A000326](https://oeis.org/A000326)
- **Verdict:** not worth keeping as evidence that the conjecture is "wild". It is a routine instance of the conjecture applied to one number. Its only value is that the chosen number's transcendence seems to be open, which makes it a slightly better example than Σ2^{−n²}.
