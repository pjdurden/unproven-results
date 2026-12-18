# The digits of an irrational algebraic number differ infinitely often from every real-time sequence, even after letter-to-letter recoding

- Hypothesis: #91 Hartmanis-Stearns conjecture ([file](../../hypotheses/091-hartmanis-stearns-conjecture.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [091-the-digits-of-an-irrational-algebraic-number-differ-infinite-try2.lean](091-the-digits-of-an-irrational-algebraic-number-differ-infinite-try2.lean)

## Result
Fix a base b ≥ 2 and an irrational algebraic real x, and take any base-b expansion d of the fractional part of x. Take any finite alphabet of size m, any digit sequence e over that alphabet that a multi-stack machine prints in real time, and any letter-to-letter recoding φ from that alphabet to base-b digits. Then d(n) ≠ φ(e(n)) for infinitely many n.

So no real-time machine can produce the digits of x, even if it is allowed finitely many mistakes and a recoding of its output alphabet. This follows from the hypothesis, and the hypothesis only covers machines that print every digit exactly.

## How it follows from the hypothesis
1. **Lifting a machine to carry a counter.** Any TM2 program over a variable set σ can be turned into one over σ × C. Each statement only acts on the first component, and the extra component is left alone (`hsLiftStmt`). By induction on statements, running the lifted statement on (v, x) gives the original result with x unchanged (`hsStepAux_lift`).
2. **One counter tick per step.** Before running the lifted statement, each label first applies a `load` that sets the counter to g(counter) (`hsLiftMachine`). So whenever the original machine steps from c to c', the lifted machine steps from (c, x) to (c', g x) (`hsStep_lift`).
3. **A saturating counter.** We use the counter values 0, ..., N+1, with value min(n, N+1) at step n (`hsCtr`, `hsCtr_succ`). This has finitely many states, so the new machine still has a finite state.
4. **Patching finitely many digits.** Suppose e is real-time computable and d(n) = φ(e(n)) for all n ≥ N. The new output function reads the counter i. If i ≤ N it prints d(i − 1). Otherwise it prints φ applied to the old output. This machine prints d in real time (`rt_of_eventually_eq`).
5. **Applying the hypothesis.** If the conclusion failed for some N, step 4 would make d real-time computable. Then x is real-time computable in base b, so by the hypothesis x is rational or transcendental. Both contradict the assumption that x is irrational and algebraic.

## Why the hypothesis is needed
Without it, nothing rules out an irrational algebraic number like √2 − 1 having a base-2 expansion that a real-time multi-stack machine prints exactly. Deciding this is the open Hartmanis–Stearns problem. The Result says something stronger: the expansion stays away from real-time sequences even after finite edits and recoding. The machine construction in steps 1 to 4 holds without the hypothesis. It reduces the stronger statement to the conjecture, and the conjecture supplies the transcendence step.

```lean
def Result : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ x : ℝ, Irrational x → IsAlgebraic ℚ x →
    ∀ d : ℕ → Fin b,
      HasSum (fun n => ((d n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1)) (Int.fract x) →
    ∀ m : ℕ, ∀ e : ℕ → Fin m, RealTimeComputableSeq m e →
    ∀ φ : Fin m → Fin b, ∀ N : ℕ, ∃ n, N ≤ n ∧ d n ≠ φ (e n)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches `Result` with nothing extra. It covers every b ≥ 2, every irrational algebraic x, and every base-b expansion d of fract(x) (the statement correctly says "any expansion"). It covers every real-time sequence e over a finite alphabet Fin m and every letter-to-letter map φ. "Differ infinitely often" is exactly ∀N ∃n ≥ N, d n ≠ φ(e n). The gloss "even if it is allowed finitely many mistakes" is a fair reading of the same statement.
- **From the wild part.** The Result depends on the conjecture only because it is the conjecture again, slightly reworded. Set m = b, φ = id and N = 0. The Result then says that no expansion of an irrational algebraic x is real-time computable, which is the contrapositive of `Hypothesis`. So the Result implies the Hypothesis. The other direction is steps 1–4: real-time sequences stay real-time after a letter-to-letter recoding and after finitely many digits are changed. Both facts are standard and routine. The two statements are therefore equivalent, and the hypothesis supplies all of the content. The only addition is a closure property that has been known for decades. This is the "restatement or special case" situation, so FROM_WILD = NO. The `Hypothesis` model is also not degenerate: TM2 makes one bounded statement block per step, and the state is finite. That doesn't save the Result, though, because its strength is the conjecture's own strength.
- **Novelty.** The conjecture is Hartmanis–Stearns (1965). Real-time generable sequences being closed under finite modification and under codings is classical. It appears in the machinery of Fischer–Meyer–Rosenberg, "Time-restricted sequence generation" (JCSS). Adamczewski–Cassaigne–Le Gonidec also work explicitly with letter-to-letter morphisms (codings) applied to real-time and automatic sequences. My search turned up no source stating exactly "differs infinitely often even after a coding," but that is a direct corollary of the conjecture plus these well-known closures, so I count it as known folklore.
- **Searches:** I ran one query: "Hartmanis-Stearns conjecture real-time computable sequences closed under finite modification letter-to-letter morphism". It returned the Adamczewski et al. paper, the Fischer–Meyer–Rosenberg paper and the Wikipedia page. It did not return a source stating the finite-modification closure explicitly.
- **Verdict:** not worth keeping. It's an equivalent reformulation of the conjecture.

Sources:
- [Adamczewski–Cassaigne–Le Gonidec, On the computational complexity of algebraic numbers: the Hartmanis–Stearns problem revisited](https://arxiv.org/pdf/1601.02771)
- [Fischer–Meyer–Rosenberg, Time-Restricted Sequence Generation](https://people.csail.mit.edu/meyer/time-restricted-sequence-generation-jcss.pdf)
- [Wikipedia: Hartmanis–Stearns conjecture](https://en.wikipedia.org/wiki/Hartmanis%E2%80%93Stearns_conjecture)
- [Freivalds, Hartmanis-Stearns Conjecture on Real Time and Transcendence](https://rd.springer.com/chapter/10.1007/978-3-642-27654-5_9)
