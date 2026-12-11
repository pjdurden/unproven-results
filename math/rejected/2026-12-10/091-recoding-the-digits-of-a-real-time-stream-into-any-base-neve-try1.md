# Recoding the digits of a real-time stream into any base never gives an algebraic irrational

- Hypothesis: #91 Hartmanis-Stearns conjecture ([file](../../hypotheses/091-hartmanis-stearns-conjecture.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [091-recoding-the-digits-of-a-real-time-stream-into-any-base-neve-try1.lean](091-recoding-the-digits-of-a-real-time-stream-into-any-base-neve-try1.lean)

## Result
Start with a digit stream that a multi-stack machine prints in real time in some base b ≥ 2. Recode it digit by digit with any map g into any base b' ≥ 2, and read the recoded stream as a base-b' fraction. The resulting real number is either rational or transcendental.

The base can change, and the recoding does not have to be injective or respect digit values. For example, you can take the bits of a real-time binary stream and read them as decimal digits, or send each digit to any symbol you like in base 7. None of these can produce √2 − 1, the fractional part of the golden ratio, or any other irrational algebraic number.

## How it follows from the hypothesis
1. **Recoding costs nothing in real time** (`rt_comp`). Suppose a machine prints d in base b. Keep the same machine and the same run, and change only the output map from `out` to `g ∘ out`. The machine now prints `g ∘ d` in base b'. So `g ∘ d` is real-time computable in base b'.
2. **The recoded number lies in [0, 1]** (`digit_sum_bound`). Every term is nonnegative, so y ≥ 0. Each digit is at most b' − 1, so comparing term by term with Σ (b' − 1)/b'^(n+1) gives y ≤ 1. That series sums to 1 by Mathlib's geometric series, since ((b' − 1)/b') · (1 − 1/b')⁻¹ = 1.
3. **Case y = 1.** Then y is rational.
4. **Case y < 1.** Then 0 ≤ y < 1, so `Int.fract y = y`. The series therefore sums to `Int.fract y`, and together with step 1 this gives `RealTimeComputableReal b' y`. The Hartmanis–Stearns hypothesis in base b' finishes the proof.

## Why the hypothesis is needed
Without the conjecture, nothing known stops a real-time machine from printing the expansion of an irrational algebraic number. That is the open Hartmanis–Stearns problem, and the Result contains it as the case b' = b, g = id.

The Result also says more than the conjecture applied to a single number. Recoding can scramble digit values and change the base freely, which breaks every arithmetic link between the old number and the new one. The conjecture still rules out an algebraic irrational as the outcome, because real-time computability survives the recoding.

```lean
/-- Reading a real-time digit stream through any digit recoding `g` into any base
`b' ≥ 2` always gives a rational or transcendental number. -/
def Result : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ d : ℕ → Fin b, RealTimeComputableSeq b d →
  ∀ b' : ℕ, 2 ≤ b' → ∀ g : Fin b → Fin b', ∀ y : ℝ,
    HasSum (fun n => ((g (d n) : ℕ) : ℝ) / (b' : ℝ) ^ (n + 1)) y →
    (∃ q : ℚ, y = (q : ℝ)) ∨ Transcendental ℚ y
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English text says what `Result` says: for a real-time stream d in base b, any recoding g into any base b' ≥ 2 that converges to y gives a y that is rational or transcendental. The y = 1 boundary case is handled and the examples are correct. It claims no more than that.
- **From the wild part.** `Result` does need the conjecture, but only in a trivial way. It is the conjecture with a standard closure fact attached, so it is really a restatement. Two points:
  - Changing the output map from `out` to `g ∘ out` shows that real-time sequences stay real-time under codings. That is folklore, a one-line change to the model.
  - With b' = b and g = id, `Result` becomes the hypothesis itself, at least for numbers in [0, 1). So `Result` is equivalent to `Hypothesis`, not a consequence of it.
  - The English claim that recoding "breaks every arithmetic link" is beside the point. The Hartmanis–Stearns conjecture is already stated for every real-time digit sequence in every base, so a recoded stream is just another instance of the same conjecture. The leftover argument that y is in [0, 1] and equals `Int.fract y` is bookkeeping.
  - The hypothesis is used by instantiating it, nothing more, and the conclusion adds nothing to it.
- **Novelty.** Real-time generable sequences are closed under codings (letter-to-letter morphisms), and that is standard background. Hartmanis–Stearns, and later Fischer–Meyer–Rosenberg, treat real-time sequences and their homomorphic images. Adamczewski's line of work states the conjecture for all bases and all real-time digit sequences, which already covers recodings. My search found no paper that states this exact corollary, and it isn't worth one. I'm calling it KNOWN because it is the conjecture in light disguise.
- **Searches:** "real-time computable sequences closed under letter-to-letter morphism coding Hartmanis Stearns".
  - [Fischer–Meyer–Rosenberg, Time-Restricted Sequence Generation](https://people.csail.mit.edu/meyer/time-restricted-sequence-generation-jcss.pdf)
  - [Hartmanis–Stearns problem revisited (arXiv 1601.02771)](https://arxiv.org/pdf/1601.02771)
  - [Adamczewski et al., complexity of algebraic numbers II](https://arxiv.org/pdf/math/0511677)
  - [Endrullis et al., transduction of morphic sequences](https://arxiv.org/pdf/1406.1754)
  - [Pisot morphic words transcendence (arXiv 2405.05279)](https://arxiv.org/pdf/2405.05279)
- **Verdict:** discard.
