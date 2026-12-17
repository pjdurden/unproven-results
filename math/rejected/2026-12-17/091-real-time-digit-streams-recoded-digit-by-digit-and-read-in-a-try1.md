# Real-time digit streams, recoded digit by digit and read in any base, never give irrational algebraic numbers

- Hypothesis: #91 Hartmanis-Stearns conjecture ([file](../../hypotheses/091-hartmanis-stearns-conjecture.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [091-real-time-digit-streams-recoded-digit-by-digit-and-read-in-a-try1.lean](091-real-time-digit-streams-recoded-digit-by-digit-and-read-in-a-try1.lean)

## Result
Suppose a real-time multi-stack machine (as in `RealTimeComputableSeq`) prints a digit sequence `d : ℕ → Fin b`. Take any relabelling of digits `f : Fin b → Fin c` with `c ≥ 2`, and read the relabelled stream as a base-`c` expansion:

s = Σₙ f(d n) / c^(n+1).

Then `s` is rational or transcendental. The input base `b` and the output base `c` are unrelated, and `f` can be any map, including one that is not injective.

Two examples:
- Doubling every binary digit and reading the result in base 3 maps a real-time binary stream into the Cantor set. No such point is an irrational algebraic number.
- Keeping only the parity of each decimal digit and reading the result in binary gives a rational or a transcendental number.

## How it follows from the hypothesis
1. **Recoding keeps real-time computability (`rt_recode`).** Use the same machine and the same run, and change only the output map from `out` to `f ∘ out`. So `f ∘ d` is real-time computable in base `c`.
2. **Bounding each term (`term_bound`).** Each digit is at most `c - 1`. So the n-th term lies between 0 and `(c-1)/c · (1/c)^n`.
3. **Summing the bound (`geom`).** The geometric series of these bounds has sum `(c-1)/c · (1 - 1/c)⁻¹ = 1`.
4. **The series converges and `0 ≤ s ≤ 1` (`summable_term`, `value_bounds`).** This follows from steps 2 and 3 by comparison.
5. **The case `s = 1`.** Then `s` is rational.
6. **The case `s < 1`.** Here `Int.fract s = s`, so the series is a base-`c` expansion of the fractional part of `s`. By step 1, `s` is real-time computable in base `c`. The Hartmanis-Stearns hypothesis, applied with base `c ≥ 2`, then says `s` is rational or transcendental.

## Why the hypothesis is needed
Take `c = b` and let `f` be the identity. Then Result says that every real in `[0,1]` whose base-`b` digits are produced in real time is rational or transcendental. That is the Hartmanis-Stearns conjecture on the unit interval, which is open. Mathlib also has no way to rule out a real-time machine printing the digits of an irrational algebraic number, so Result cannot be proved without the hypothesis. With the hypothesis, the closure property (step 1) and the convergence bounds (steps 2 to 4) carry it from the given base and digits to every relabelling and every output base.

```lean
/-- The real number obtained by reading a digit stream `e` as a base-`c` expansion. -/
def recodedValue (c : ℕ) (e : ℕ → Fin c) : ℝ :=
  ∑' n, ((e n : ℕ) : ℝ) / (c : ℝ) ^ (n + 1)

/-- Recoding the output of any real-time machine digit by digit and reading it
in any base `c ≥ 2` never produces an irrational algebraic number. -/
def Result : Prop :=
  ∀ (b c : ℕ), 2 ≤ c → ∀ (d : ℕ → Fin b), RealTimeComputableSeq b d →
    ∀ f : Fin b → Fin c,
      (∃ q : ℚ, recodedValue c (f ∘ d) = (q : ℝ)) ∨
        Transcendental ℚ (recodedValue c (f ∘ d))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says the same thing as `Result`. The machine prints `d` in real time, `f : Fin b → Fin c` is any digit map, `c ≥ 2`, and the recoded value `Σ f(d n)/c^(n+1)` is rational or transcendental. It claims nothing extra. The Cantor-set and parity examples are plain special cases, no stronger than the theorem.
- **Not from the wild part: the Result is the hypothesis restated.**
  - **The recoding step is trivial.** Step 1 (`rt_recode`) keeps the same machine and run and only changes the output map to `f ∘ out`. That is a modelling fact about the definition of `RealTimeComputableSeq`, not mathematics.
  - **The rest is routine bookkeeping.** Steps 2–5 are a geometric-series bound showing `0 ≤ s ≤ 1`, the case `s = 1`, and `Int.fract s = s` when `s < 1`.
  - **The hypothesis is used once, directly.** It is applied to the recoded stream in base `c`. All the real content (no irrational algebraic number has real-time digits) comes straight from the hypothesis.
  - **The two statements are equivalent.** The submission's own "Why the hypothesis is needed" section shows that `f = id`, `c = b` gives back the full Hartmanis–Stearns conjecture on [0,1]. A real number differs from its fractional part by an integer, so the conjecture on [0,1] is equivalent to the conjecture on all reals. And because recoding preserves real-time computability, Hypothesis implies Result in one step. So Result is just the hypothesis with a renamed digit alphabet.
- **Nothing new.** Changing each output digit by a fixed map (a "coding") is a standard operation in this area. Adamczewski et al. define codings and use them throughout. Real-time machines can apply one with constant work per step, which is folklore. Meyer's paper relates real-time generable sequences to their homomorphic images. I found no source that states this exact corollary, but there is nothing in it to publish.
- **Search:** "Hartmanis-Stearns conjecture real-time computable sequences closed under coding letter-to-letter morphism".
- **Verdict:** not worth keeping. It is the open conjecture plus a trivial closure property and convergence bookkeeping.

Sources:
- [Adamczewski et al., "On the computational complexity of algebraic numbers: the Hartmanis–Stearns problem revisited" (arXiv 1601.02771)](https://arxiv.org/pdf/1601.02771)
- [Meyer, "Time-Restricted Sequence Generation"](https://people.csail.mit.edu/meyer/time-restricted-sequence-generation-jcss.pdf)
- [Wikipedia: Hartmanis–Stearns conjecture](https://en.wikipedia.org/wiki/Hartmanis%E2%80%93Stearns_conjecture)
