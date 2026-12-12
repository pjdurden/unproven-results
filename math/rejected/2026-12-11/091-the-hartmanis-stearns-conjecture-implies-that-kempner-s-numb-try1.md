# The Hartmanis–Stearns conjecture implies that Kempner's number Σ 2^(-2^k) is transcendental

- Hypothesis: #91 Hartmanis-Stearns conjecture ([file](../../hypotheses/091-hartmanis-stearns-conjecture.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [091-the-hartmanis-stearns-conjecture-implies-that-kempner-s-numb-try1.lean](091-the-hartmanis-stearns-conjecture-implies-that-kempner-s-numb-try1.lean)

## Result
Kempner's number κ = Σ_{k≥0} 2^(-2^k) = 0.110100010000000100…₂ is transcendental over ℚ. Its binary digit at position n (n = 0, 1, 2, …) is 1 exactly when n+1 is a power of 2.

## How it follows from the hypothesis
1. **A two-stack machine (`kM`).** It has two stacks of a one-letter alphabet, labels `Option Bool` and a one-bit state. Label `some x` means "drain stack x". Each step pops stack x.
   - If the pop succeeds, it pushes two symbols onto the other stack and prints 0.
   - If stack x is empty, it pushes one symbol onto the other stack, switches roles and prints 1.
   - A start label prints the first 1.
2. **One step of the machine (`kStep_spec`).** The machine is modelled by the abstract map `kStep`, which sends (x, a+1, b) to (x, a, b+2) and (x, 0, b) to (!x, b+1, 0). The lemma shows that one TM2 step on the encoded configuration `kCfg` does exactly what `kStep` does. `kRun_step` turns this into a never-halting run `kRun`, and `kD_rt` shows that the digit sequence `kD` is computable in real time.
3. **What the machine prints (`kStep_iter`, `kStep_phase`, `kSt_pow`).**
   - Starting from (x, a, 0), t ≤ a steps reach (x, a−t, 2t), and a+1 steps reach (!x, 2a+1, 0).
   - So at time 2^j − 1 the state is (x_j, 2^j − 1, 0).
   - `kDig_pow` and `kDig_false` (with `exists_phase`) show that the printed digit at position n is 1 exactly when n = 2^j − 1.
4. **The digits add up to κ (`kD_hasSum`).** Reindexing along the injective map j ↦ 2^j − 1 gives Σ_n d_n/2^(n+1) = κ.
5. **The fractional part (`k_lt_one`, `k_rtc`).** Comparing with a geometric series, with one strict inequality, gives 0 ≤ κ < 1, so the fractional part of κ is κ itself. Hence κ is computable in real time in base 2.
6. **κ is irrational (`irr_core`, `k_irrational`).** Suppose κ·D = P with D ≥ 1. Take J = 2D and E = 2^J.
   - D·2^E·(κ − Σ_{i≤J} 2^(-2^i)) is an integer.
   - It is positive, and it is at most 2D/2^E < 1.
   - That is a contradiction.
7. **Conclusion (`main`).** The hypothesis says κ is rational or transcendental. Step 6 rules out rational, so κ is transcendental.

## Why the hypothesis is needed
Everything the Lean proof does by itself is elementary: running a finite machine, counting, and showing κ is irrational. Irrationality says nothing about whether κ is algebraic of degree 2 or more. Without the hypothesis, the only known way to show κ is transcendental is Mahler's functional-equation method, which works with f(z) = Σ z^(2^k) and f(z²) = f(z) − z. Mathlib has nothing comparable to that method. The hypothesis supplies exactly the missing step: once κ has a real-time digit printer, irrational upgrades to transcendental.

```lean
def Result : Prop := Transcendental ℚ (∑' k : ℕ, (1 / 2 : ℝ) ^ (2 ^ k))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** `Result` says exactly that Σ_{k≥0} (1/2)^(2^k) is transcendental over ℚ. The English summary states the same thing, and the "implies" framing just describes the Hypothesis → Result link. The sum starts at k = 0, so the value is ≈ 0.8164 (OEIS A007404), which is below 1. The fractional-part step is therefore fine. No mismatch.
- **FROM_WILD: NO. Result is a 110-year-old theorem.** Kempner proved Kempner's number transcendental in 1916, and that is where the name comes from. Adamczewski, "The many faces of the Kempner number" (J. Integer Sequences 16 (2013), Art. 13.2.15), gives five independent proofs. The first is described as "totally elementary" and digit-based. Mahler's method and the Subspace Theorem also prove it. So the writeup is wrong to say that "without the hypothesis, the only known way … is Mahler's functional-equation method." That would only matter as a gap in Mathlib, not as a gap in mathematics. Leaning on an open conjecture to prove a known theorem adds nothing mathematically.
- **The hypothesis is used in a trivial, instantiated way.** The proof plugs in one specific number with a toy real-time printer: a two-stack machine printing 1 at positions 2^j − 1. The proof itself only shows irrationality. The conjecture's wild content, that no irrational algebraic number is real-time computable, is never tested, because κ was already known to be transcendental. This is the standard sanity check *consistent with* Hartmanis–Stearns, not a consequence that rests on it. All the real work is in the modelling (TM2 simulation, digit bookkeeping, HasSum reindexing) plus an elementary irrationality argument.
- **Novelty.** The transcendence is classical (1916). It is also folklore that κ and other automatic numbers are real-time computable and transcendental. Adamczewski–Bugeaud and the "Hartmanis–Stearns problem revisited" paper (arXiv 1601.02771) show that automatic reals are transcendental unconditionally. That result covers κ and the whole class of easily printed sparse expansions, without the conjecture.
- **Verdict.** Not worth keeping as a result. At most it is a Lean formalisation exercise: a real-time TM2 printer for Kempner's number plus irrationality. Calling it a consequence of Hartmanis–Stearns is misleading.

Searches: "Kempner number sum 2^(-2^k) transcendental Kempner 1916 real-time computable Hartmanis-Stearns".

Sources:
- [The many faces of the Kempner number (arXiv)](https://arxiv.org/pdf/1303.1685)
- [JIS Vol. 16, Art. 13.2.15 (Adamczewski)](https://cs.uwaterloo.ca/journals/JIS/VOL16/Adamczewski/adam6.html)
- [Kempner number – Wikipedia](https://en.wikipedia.org/wiki/Kempner_number)
- [OEIS A007404](https://oeis.org/A007404)
- [On the computational complexity of algebraic numbers: the Hartmanis–Stearns problem revisited](https://arxiv.org/pdf/1601.02771)
- [Hartmanis–Stearns conjecture – Wikipedia](https://en.wikipedia.org/wiki/Hartmanis%E2%80%93Stearns_conjecture)
