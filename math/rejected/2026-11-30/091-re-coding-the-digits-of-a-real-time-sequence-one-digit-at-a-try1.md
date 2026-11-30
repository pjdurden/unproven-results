# Re-coding the digits of a real-time sequence one digit at a time never gives an irrational algebraic number

- Hypothesis: #91 Hartmanis-Stearns conjecture ([file](../../hypotheses/091-hartmanis-stearns-conjecture.md), [Lean](../../formal/H091.lean))
- Date: 2026-11-30
- Status: REJECTED
- Lean: [091-re-coding-the-digits-of-a-real-time-sequence-one-digit-at-a-try1.lean](091-re-coding-the-digits-of-a-real-time-sequence-one-digit-at-a-try1.lean)

## Result
Take any digit sequence d in base b that a multi-stack machine prints in real time. Take any digit map f from base-b digits to base-c digits, with c ≥ 2. Read the recoded digits f(d 0), f(d 1), ... as a base-c expansion. The real number you get is rational or transcendental.

Here is an example. Print the decimal digits of a real-time real, reduce each digit mod 2, and read the result as a binary fraction. The number you get can never be irrational and algebraic. The same holds for any letter-by-letter recoding and any change of the base you read in.

## How it follows from the hypothesis
1. Closure under recoding (`rt_map`): suppose a machine prints d in real time and outputs `out` of its internal state. Then the same machine, with output map `f ∘ out`, prints `f ∘ d` in real time. So `f ∘ d` is real-time computable in base c.
2. Upper bound (`hasSum_top`): the series Σ (c−1)/c^(n+1) sums to 1. This comes from the geometric series with ratio 1/c, using the identity 1 − 1/c = (c−1)/c.
3. Every term f(d n)/c^(n+1) lies between 0 and (c−1)/c^(n+1). Comparing sums term by term gives 0 ≤ x ≤ 1.
4. If x = 1, then x is rational.
5. If x < 1, then Int.fract x = x. So the recoded digit sequence is a real-time computable base-c expansion of the fractional part of x. The hypothesis, applied with base c ≥ 2, shows that x is rational or transcendental.

## Why the hypothesis is needed
Take f to be the identity and c = b. Then the Result says exactly that every real-time computable base-b real in [0,1] is rational or transcendental, which is the open Hartmanis–Stearns conjecture. So a proof of the Result that did not use the hypothesis would settle that open problem. The hypothesis is the only source of the transcendence information. The other steps are the closure of real-time machines under output recoding and the bound that places x in [0,1].

```lean
def Result : Prop :=
  ∀ b c : ℕ, 2 ≤ c → ∀ d : ℕ → Fin b, RealTimeComputableSeq b d →
    ∀ f : Fin b → Fin c, ∀ x : ℝ,
      HasSum (fun n => ((f (d n) : ℕ) : ℝ) / (c : ℝ) ^ (n + 1)) x →
        (∃ q : ℚ, x = (q : ℝ)) ∨ Transcendental ℚ x
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **This isn't worth keeping. The Result is the Hartmanis–Stearns hypothesis restated with an output-recoding step added, and that step adds nothing.**

- **MATCH:** The English matches the Lean. It covers any base b, any c ≥ 2, any digit map f : Fin b → Fin c, and any real-time d, and concludes that the base-c value of f ∘ d is rational or transcendental. The mod-2 example is a correct special case. The English claims nothing beyond the Lean.
- **FROM_WILD (NO) ,  the Result is a restatement:**
  - **Hypothesis ⇒ Result:** The proof only changes the output map from `out` to `f ∘ out` (`rt_map`) and shows x lies in [0,1] using the geometric series. The deep content is the hypothesis applied directly, with nothing built on top of it.
  - **Result ⇒ Hypothesis:** Take f = id and c = b. Then x equals Int.fract y, where y is the real in the Hypothesis. A real is rational or transcendental exactly when its fractional part is, since y − fract y is an integer. So the Result gives the full Hypothesis.
  - **No reach beyond the hypothesis:** The two statements are equivalent, and the submission's own "why the hypothesis is needed" section says so. Changing the base you read in, or recoding letter by letter, does not get past the hypothesis, because f ∘ d is itself real-time computable. You only ever end up applying the hypothesis to another real-time sequence.
- **NOVELTY (KNOWN):** The statement is the Hartmanis–Stearns conjecture itself. Closure of real-time sequences under letter-to-letter codings is a basic property that comes straight from the definition: you change the output map and leave the machine alone. My search found no paper that states it as a separate result. The closest is Meyer (1969), which discusses homomorphic images of real-time generable sequences. The Hartmanis–Stearns problem is still open for multistack machines. Adamczewski, Cassaigne and Le Gonidec settled it for deterministic pushdown (one-stack) machines; the search tool's summary wrongly says their result covers multistack machines.
- **Search:** "Hartmanis-Stearns conjecture real-time computable sequences closed under coding letter-to-letter morphism".
- **Sources:**
  - [Wikipedia: Hartmanis–Stearns conjecture](https://en.wikipedia.org/wiki/Hartmanis%E2%80%93Stearns_conjecture)
  - [Adamczewski–Cassaigne–Le Gonidec, arXiv:1601.02771](https://arxiv.org/pdf/1601.02771)
  - [Meyer, Time-Restricted Sequence Generation](https://people.csail.mit.edu/meyer/time-restricted-sequence-generation-jcss.pdf)
  - [Adamczewski–Bugeaud, arXiv:math/0601604](https://arxiv.org/pdf/math/0601604)
