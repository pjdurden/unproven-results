# Real-time printable digit sequences never mark out an algebraic irrational pattern

- Hypothesis: #91 Hartmanis-Stearns conjecture ([file](../../hypotheses/091-hartmanis-stearns-conjecture.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [091-real-time-printable-digit-sequences-never-mark-out-an-algebr-try2.lean](091-real-time-printable-digit-sequences-never-mark-out-an-algebr-try2.lean)

## Result

Fix a base `b`, a digit sequence `d : ℕ → Fin b` that a real-time machine prints (one digit per step), and a set `A` of digit values which is a proper subset with at least two elements. Mark position `n` when `d n ∈ A`, and read the resulting 0/1 marker pattern as a number in an arbitrary base `c ≥ 2`:

`χ = Σ_{n : d n ∈ A} c^(-(n+1))`.

Then `χ` is never an algebraic irrational: if `χ` is algebraic over `ℚ` it is already rational. Concretely, no real-time printable sequence has a digit group whose occurrence pattern reads as `√2 - 1` in any base `c ≥ 2`.

The point is that `χ` is not the number the machine prints. It is a lossy two-letter projection of its output, re-read in an unrelated base, and one machine produces infinitely many such numbers (one per base `c`, one per group `A`), all of which are forced into "rational or transcendental" simultaneously.

## How it follows from the hypothesis

1. Recoding lemma: in the definition of real-time computability, the base enters only through the read-out `out : σ → Fin b`. Composing `out` with any map `φ : Fin b → Fin c` leaves the machine, the labels, the stacks and the whole configuration orbit untouched, so `φ ∘ d` is printable in real time in base `c`. One machine therefore witnesses real-time computability in every base at once.
2. Take `φ` to be the indicator of `A`, landing in `Fin c` (possible because `c ≥ 2`). The marker sequence `n ↦ [d n ∈ A]` is printable in real time in base `c`.
3. Comparison with `Σ 2^(-(n+1)) = 1` gives summability and `0 ≤ χ ≤ 1`.
4. If `χ < 1` then `Int.fract χ = χ`, so the marker series is literally a base-`c` expansion of the fractional part of `χ`, and `χ` is a real-time computable real in base `c`.
5. The hypothesis, applied in base `c` to `χ` (not to the machine's own number), gives: `χ` is rational or transcendental. Being algebraic rules out transcendence, so `χ` is rational.
6. `√2 - 1` is algebraic (root of `X² + 2X - 1`) and irrational, so it is excluded by step 5.
7. Edge case `χ = 1`: then `χ` is rational outright, and `1 ≠ √2 - 1` because `√2 < 2`.

## Why the hypothesis is needed

Nothing unconditional controls the arithmetic nature of a marker pattern. The conclusion is not about the machine's output value `x` at all: the group `A` has at least two elements, so the projection collapses digits and destroys `x`, and the base `c` is unrelated to `b`, so `χ` is not a `ℚ`-affine transform of `x` either. Hence no instance of the hypothesis about `x` itself is recoverable from the Result, and conversely the Result constrains numbers about which the hypothesis says nothing directly until the recoding lemma of step 1 is in place. Without the hypothesis, a real-time machine whose marker pattern sums to a quadratic irrational in some base is not excluded by any elementary argument; the marker pattern has no a priori periodicity and no a priori Diophantine property. The hypothesis is applied in step 5 to infinitely many derived numbers, one per `(A, c)`, and that is what rules all of them out at once. The class of machines involved is nonempty: constant sequences are printable in real time (`const_realTime` below).

```lean
/-- The base-`c` value of the 0/1 pattern that marks the positions where the digit
of `d` lies in the group `A`. -/
def markValue (b c : ℕ) (A : Finset (Fin b)) (d : ℕ → Fin b) : ℝ :=
  ∑' n : ℕ, (if d n ∈ A then (1 : ℝ) else 0) / (c : ℝ) ^ (n + 1)

/-- For a digit sequence printable in real time and a digit group `A` that is a
proper subset with at least two elements, the base-`c` value of the occurrence
pattern of `A` is never an algebraic irrational, in any base `c ≥ 2`; in
particular it is never `√2 - 1`. -/
def Result : Prop :=
  ∀ b : ℕ, ∀ d : ℕ → Fin b, RealTimeComputableSeq b d →
    ∀ A : Finset (Fin b), 2 ≤ A.card → A.card < b →
      ∀ c : ℕ, 2 ≤ c →
        (IsAlgebraic ℚ (markValue b c A d) → ∃ q : ℚ, markValue b c A d = (q : ℝ)) ∧
          markValue b c A d ≠ Real.sqrt 2 - 1
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND

NOTES:

**MATCH.** The "Result" section states what the Lean says:
- The quantifiers agree: every b, every real-time d, every A with 2 ≤ |A| < b, and every c ≥ 2.
- The conclusions agree: algebraic implies rational, and the value is never √2 − 1.

This YES covers the stated theorem only. The "Why the hypothesis is needed" commentary makes claims that are not in the Lean, and some are false (see below).

**FROM_WILD.** The Result is a special case of the hypothesis in different notation.
- **Forward direction:** The marker sequence [d n ∈ A] is itself a real-time 0/1 sequence, because only the read-out map `out` changes. So χ is itself a real-time computable real in base c. The proof applies the hypothesis once to χ and reads off the conclusion. Steps 1–4 are bookkeeping, and the √2 − 1 clause is just an example of an algebraic irrational.
- **Converse:** Take any real-time 0/1 sequence e. View it as a sequence in Fin 3 (change only `out`) and set A = {1,2}, so |A| = 2 < 3. Then [d n ∈ A] = e n, and markValue is exactly Σ e(n)/c^(n+1). So the Result is equivalent to the hypothesis restricted to expansions with digits 0 and 1, in all bases c. In particular, it contains the full base-2 Hartmanis–Stearns conjecture.
- **False claims in the commentary:** It says that no instance of the hypothesis about x is recoverable from the Result, and that the projection "destroys x". The construction above refutes both: with c = 2, every base-2 instance is recovered. The condition |A| ≥ 2 does not prevent this, because A may contain a digit that never occurs.
- **"Infinitely many numbers at once":** This is only the hypothesis's own universal quantifier over bases and reals. No new mechanism or consequence appears.

The Result does depend on an open statement, since it contains the base-2 conjecture. But it fails the test because it is a restatement or special case, with the hypothesis merely instantiated.

**NOVELTY.** I ran three web searches: closure of real-time sequences under coding or projection, the Adamczewski–Cassaigne–Le Gonidec paper, and 0/1 or characteristic-sequence versions of the conjecture. I read only the search summaries, not the full papers. None showed this exact marker-pattern statement. That is weak evidence of novelty, since closure under a letter-to-letter output map is immediate from the definition and the rest is the conjecture itself.

Sources:
- [Hartmanis–Stearns conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Hartmanis%E2%80%93Stearns_conjecture): statement and open status.
- [Adamczewski, Cassaigne, Le Gonidec, arXiv:1601.02771](https://arxiv.org/abs/1601.02771): closest related work, with unconditional results for deterministic pushdown automata and some tag machines.
- [Fischer, Meyer, Rosenberg, Time-Restricted Sequence Generation](https://people.csail.mit.edu/meyer/time-restricted-sequence-generation-jcss.pdf): background on real-time sequence generation.
- [Real-Time Computability of Real Numbers by Chemical Reaction Networks, arXiv:1803.10267](https://arxiv.org/abs/1803.10267v1): the analogous question in another model.

**Verdict:** not worth keeping.
