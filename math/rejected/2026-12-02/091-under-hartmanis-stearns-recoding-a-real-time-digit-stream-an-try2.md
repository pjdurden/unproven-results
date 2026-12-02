# Under Hartmanis–Stearns, recoding a real-time digit stream and reading it in any base gives a rational or transcendental number

- Hypothesis: #91 Hartmanis-Stearns conjecture ([file](../../hypotheses/091-hartmanis-stearns-conjecture.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [091-under-hartmanis-stearns-recoding-a-real-time-digit-stream-an-try2.lean](091-under-hartmanis-stearns-recoding-a-real-time-digit-stream-an-try2.lean)

## Result
Take any digit sequence d in base b that a multi-stack machine prints in real time, meaning exactly one digit per step. Apply any map f from base-b digits to base-c digits, with c ≥ 2, to each digit. Then read the new stream as a base-c expansion, giving the real number ∑ f(d n) / c^(n+1). That number is rational or transcendental.

Some special cases: take the base-2 digits of a real-time number and read them as decimal digits. Or merge digit classes, for example by sending every nonzero digit to 1. Or move to a larger base. Any number built this way is never an irrational algebraic number.

## How it follows from the hypothesis
1. **Relabelling keeps real time.** If a TM2 machine with output map `out` prints d, then the same machine with output map `f ∘ out` prints `f ∘ d` in real time (`relabel`).
2. **A geometric bound.** The series ∑ (c−1)/c^(n+1) has sum exactly 1. This comes from the geometric series in 1/c (`bound_hasSum`).
3. **The value lies in [0, 1].** Each recoded digit is between 0 and c−1. So the recoded series is summable by comparison with step 2, and its value v satisfies 0 ≤ v ≤ 1.
4. **Case v < 1.** Then `Int.fract v = v`. So `f ∘ d` is a real-time base-c expansion of the fractional part of v. The hypothesis with base c then says v is rational or transcendental.
5. **Case v = 1.** Then v is rational.

## Why the hypothesis is needed
The recoded number is usually a new number with no known arithmetic properties. Suppose d is a complicated real-time sequence whose own value is only known to be transcendental through the conjecture. After its digits are merged by a non-injective f and read in another base, nothing in transcendence theory says anything about the result, even when d's original number is understood. No unconditional method rules out an algebraic irrational value for these numbers in general. The proof only works because the conjecture covers every real-time digit stream in every base, and real-time machines are closed under recoding their output.

```lean
/-- The real number in `[0, 1]` whose base-`c` digits are the sequence `e`. -/
def recodedValue (c : ℕ) (e : ℕ → Fin c) : ℝ :=
  ∑' n : ℕ, ((e n : ℕ) : ℝ) / (c : ℝ) ^ (n + 1)

/-- Recode any real-time base-`b` digit stream by a digit map `f`, then read it in
base `c ≥ 2`: the resulting real is rational or transcendental. -/
def Result : Prop :=
  ∀ b c : ℕ, 2 ≤ c → ∀ d : ℕ → Fin b, RealTimeComputableSeq b d →
    ∀ f : Fin b → Fin c,
      (∃ q : ℚ, recodedValue c (f ∘ d) = (q : ℝ)) ∨
        Transcendental ℚ (recodedValue c (f ∘ d))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The English describes Result accurately: any real-time base-b stream d, any digit map f into Fin c with c ≥ 2, and the value ∑ f(d n)/c^(n+1) is rational or transcendental. It adds nothing that Result doesn't say. Two edge cases are harmless: b = 0 is vacuous, and b = 1 forces a constant digit stream.

**FROM_WILD.** The hypothesis is used, but Result is just the hypothesis restated, so it isn't a real consequence of the wild part.
- Relabelling a TM2 machine's output with a letter-to-letter map trivially keeps it real time. This is the modelling step `relabel`.
- The recoded value lies in [0, 1]. The proof applies the hypothesis once, in base c, to this new real-time stream, and the case v = 1 is trivially rational.
- Result also implies the hypothesis back. Take c = b and f = id. Any real-time base-b expansion of Int.fract x then gives that fract x is rational or transcendental, and so is x, since x = ⌊x⌋ + fract x.
- So Result and Hypothesis are essentially equivalent: "real-time sequences are closed under codings" plus a bookkeeping step about the fractional part.
- The section on why the hypothesis is needed is beside the point. Result isn't non-trivial just because nothing proves it unconditionally. It is the conjecture applied to the stream f ∘ d, which is itself real time.

**NOVELTY.** It is folklore that real-time computable sequences are closed under letter-to-letter maps (codings). This is standard in the real-time and automatic-sequence literature, where codings of automatic or real-time words are routinely treated as staying in the same class. Fischer–Meyer–Rosenberg discuss homomorphic images of real-time sequences, and with length-preserving maps the closure is immediate. Cobham's and Hartmanis–Stearns-style statements are routinely given "for any base, any coding". No paper states this exact corollary, but there is nothing new in it.

I ran one search: "Hartmanis-Stearns conjecture real-time sequences closed under coding letter-to-letter morphism base change".

Verdict: not worth keeping.

Sources:
- [Wikipedia: Hartmanis–Stearns conjecture](https://en.wikipedia.org/wiki/Hartmanis%E2%80%93Stearns_conjecture)
- [Adamczewski–Cassaigne–Le Gonidec, arXiv:1601.02771](https://arxiv.org/pdf/1601.02771)
- [Fischer–Meyer–Rosenberg, Time-Restricted Sequence Generation](https://people.csail.mit.edu/meyer/time-restricted-sequence-generation-jcss.pdf)
- [Pisot morphic words transcendence, arXiv:2405.05279](https://arxiv.org/pdf/2405.05279)
