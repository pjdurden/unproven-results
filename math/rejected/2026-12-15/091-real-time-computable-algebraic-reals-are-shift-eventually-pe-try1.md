# Real-time computable algebraic reals are shift-eventually-periodic in every base

- Hypothesis: #91 Hartmanis-Stearns conjecture ([file](../../hypotheses/091-hartmanis-stearns-conjecture.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [091-real-time-computable-algebraic-reals-are-shift-eventually-pe-try1.lean](091-real-time-computable-algebraic-reals-are-shift-eventually-pe-try1.lean)

## Result
Suppose a real number `x` is algebraic over `ℚ` and, for one single base `b ≥ 2`, the digits of its base-`b` expansion can be printed in real time (one digit per machine step). Then for **every** base `c ≥ 2` the forward orbit of `x` under the base-`c` shift map `y ↦ fract (c * y)` repeats: there are `i < j` with `fract (c^i * x) = fract (c^j * x)`, i.e. the base-`c` expansion of `x` is eventually periodic.

The point of interest to a reader outside Lean: real-time printability in one chosen base is an assertion about a machine working in that base only, yet for algebraic inputs it forces eventual periodicity of the expansion in all bases simultaneously, with no computability assumption in those other bases.

## How it follows from the hypothesis
1. Apply the hypothesis to `b` and `x`: `x` is rational or transcendental.
2. `x` is algebraic, and `Transcendental ℚ x` is by definition `¬ IsAlgebraic ℚ x`, so the second alternative is impossible; hence `x = (q : ℝ)` for some rational `q`. This is the only place the wild claim enters, and it is what rules out an irrational algebraic real with real-time digits.
3. Fix any base `c`. Write `q = q.num / q.den` with `q.den > 0`. Then `c^m * x = (c^m * q.num) / q.den`, a fixed denominator with varying integer numerator.
4. The map `m ↦ (c^m * q.num : ZMod q.den)` goes from an infinite type to a finite type, so by pigeonhole there are `i ≠ j` with the same image; translated back, `q.den ∣ (c^j * q.num - c^i * q.num)`.
5. Numerators differing by a multiple of the denominator give reals differing by an integer, and two reals that differ by an integer have the same `Int.fract`, so `fract (c^i * x) = fract (c^j * x)`.
6. Reordering `i, j` gives the strict inequality `i < j`. Since `c` was arbitrary, this holds in every base, independently of the base `b` in which the machine ran.

## Why the hypothesis is needed
Steps 3 to 6 are unconditional arithmetic: they only show that a rational number is eventually periodic under the shift in every base. The wild content is step 2, which excludes a real-time printable irrational algebraic number.

The implication also reverses. Apply the Result with `c = b` to an algebraic `x` that is real-time computable in base `b`. The repetition `fract (b^i * x) = fract (b^j * x)` forces `(b^j - b^i) * x` to be an integer with `b^j ≠ b^i`, hence `x` is rational. If `x` is not algebraic, it is transcendental by definition. The theorem `reverse` below proves `Result → Hypothesis`, so the Result is logically equivalent to the conjecture, and any outright proof of the Result would settle the conjecture itself.

```lean
/-- `x` is eventually periodic under the base-`b` shift map `y ↦ Int.fract (b * y)`:
two different shifts of `x` have the same fractional part. For a number written as
`0.d₁d₂d₃…` in base `b`, this says that the digit expansion is eventually periodic. -/
def ShiftEventuallyPeriodic (b : ℕ) (x : ℝ) : Prop :=
  ∃ i j : ℕ, i < j ∧ Int.fract ((b : ℝ) ^ i * x) = Int.fract ((b : ℝ) ^ j * x)

/-- If an algebraic real number has, for one single base `b ≥ 2`, a base-`b` digit
sequence that can be printed in real time, then it is eventually periodic under the
shift in *every* base `c ≥ 2`. -/
def Result : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ x : ℝ, RealTimeComputableReal b x → IsAlgebraic ℚ x →
    ∀ c : ℕ, 2 ≤ c → ShiftEventuallyPeriodic c x
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**Verdict:** not worth keeping. The Result is the Hartmanis–Stearns conjecture with "rational" replaced by a textbook equivalent.

**MATCH**
- The quantifiers agree: one base `b` with real-time digits, `x` algebraic, then every base `c ≥ 2`.
- `fract(c^i x) = fract(c^j x)` with `i < j` is the standard shift form of eventual periodicity, and the English defines it that way.
- The "Why the hypothesis is needed" section goes beyond `Result`, since the converse is a separate theorem `reverse`. It is labelled as such, so I do not count it as overclaiming. I was not shown the Lean statement of `reverse`, but the argument given for it is correct.

**FROM_WILD**
- Result is not known unconditionally, and the hypothesis is used. It fails because it is a restatement.
- For any real `x` and any single base `c ≥ 2`, `ShiftEventuallyPeriodic c x` holds if and only if `x` is rational. If the fractional parts agree, `(c^j - c^i)x` is an integer with `c^j ≠ c^i`. The other direction is pigeonhole on remainders.
- Substituting this, Result reads "real-time computable and algebraic implies rational". Hypothesis reads "real-time computable implies rational or not algebraic". These are the same proposition by propositional logic.
- The submission itself says the Result is "logically equivalent to the conjecture".
- The advertised point of interest, one base forcing periodicity in all bases, has no link to machines or to the conjecture. It only says that rationality does not depend on the base. Once `x` is rational, the "every base `c`" clause is free.
- The hypothesis is applied once, to the given `b` and `x`, and the transcendental case is discarded by definition. Everything after that is elementary arithmetic about rationals.

**NOVELTY**
- KNOWN here means the content is known as an open conjecture plus a textbook fact. It does not mean Result has been proved.
- I did not find this exact "shift-eventually-periodic in every base" wording in print. That is a difference in phrasing, not in mathematics.
- The contrapositive form, that no irrational algebraic number is real-time computable, is a standard way to state the conjecture.

**Searches** (two web searches and one page fetch; I relied on result summaries and did not read the papers in full)
- "Hartmanis–Stearns conjecture real-time computable algebraic number rational eventually periodic expansion every base"
- "Hartmanis-Stearns conjecture equivalent eventually periodic irrational algebraic number real time multitape Turing machine digits"

**URLs**
- [Wikipedia: Hartmanis–Stearns conjecture](https://en.wikipedia.org/wiki/Hartmanis%E2%80%93Stearns_conjecture): the statement, plus partial results for automatic sequences and deterministic pushdown automata.
- [Adamczewski, Cassaigne, Le Gonidec, arXiv 1601.02771](https://arxiv.org/abs/1601.02771): poses the problem for irrational algebraic numbers and proves the deterministic pushdown case.
- [Real-Time Computability of Real Numbers by Chemical Reaction Networks, arXiv 1803.10267](https://arxiv.org/abs/1803.10267v1): states the conjecture as "no irrational algebraic number is real time computable by a Turing machine".
- [Real Numbers Generated by Cellular Automata, arXiv 2612.06376](https://arxiv.org/pdf/2612.06376): a 2026 paper that still describes the question as open.
