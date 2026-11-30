# If Hartmanis–Stearns holds, then b^-1 + b^-3 + b^-6 + b^-10 + ... is transcendental for every integer base b ≥ 2

- Hypothesis: #91 Hartmanis-Stearns conjecture ([file](../../hypotheses/091-hartmanis-stearns-conjecture.md), [Lean](../../formal/H091.lean))
- Date: 2026-11-30
- Status: REJECTED
- Lean: [091-if-hartmanis-stearns-holds-then-b-1-b-3-b-6-b-10-is-transcen-try2.lean](091-if-hartmanis-stearns-holds-then-b-1-b-3-b-6-b-10-is-transcen-try2.lean)

## Result
For every integer b ≥ 2, the number

  x_b = Σ_{k ≥ 0} b^{-(k+1)(k+2)/2} = b^{-1} + b^{-3} + b^{-6} + b^{-10} + ...

is transcendental. In base b, its expansion is 0.1010010001000010..., with a 1 at each triangular position.

## How it follows from the hypothesis
1. **A two-stack machine.** The machine has two stacks over a one-letter alphabet. Its label is a direction (which stack is the source), and its internal state is one bit.
   - Each step it peeks at the source stack.
   - If the source is nonempty, it moves one token from the source to the target and shows 0.
   - If the source is empty, it pushes one extra token onto the target, swaps the roles of the stacks and shows 1.

   Every step runs one bounded program and ends in a `goto`, so the machine never halts and prints one digit per step (`mach`, `step_pop`, `step_push`).
2. **Round structure.** Let tri m = 0 + 1 + ... + m. By induction, at time tri m + j (with j ≤ m), the source holds m − j tokens and the target holds j (`round_start`, `round_within`). It follows that `step` always returns a configuration (`step_cfgs`). The digit printed at time n is 1 exactly when n = tri m + m (`var_push`, `var_pop`, `decomp`). So the digit sequence is real-time computable.
3. **Value of the digits.** The digit series is summable and has support {tri m + m}. Reindexing along this injective map gives its sum as Σ_k b^{-(k+1)(k+2)/2}, using tri k + k + 1 = (k+1)(k+2)/2 (`tri_succ_eq`). Comparing with the geometric series Σ 1/2/2^n = 1 shows the sum lies in [0, 1). So the sum equals its own fractional part, and x_b is real-time computable in base b.
4. **Irrationality.** For every K, the tail Σ_i e_{K+i} b^{-(i+1)} equals b^K x − A_K for some integer A_K (`tail_sum`). Suppose x = p/q. Take L = q, so q < b^L. Starting at N = tri L, the next L digits are 0 and then a 1 follows. This bounds the tail t: 0 < t ≤ b^{-L}. Then q·t = b^N p − q·A_N is an integer strictly between 0 and 1, which is impossible (`irrat_of_gaps`).
5. **Conclusion.** The hypothesis says x_b is rational or transcendental. Step 4 rules out rational.

## Why the hypothesis is needed
Steps 1 to 4 are unconditional. They show that x_b is irrational and has a real-time printable expansion. Nothing in them, and nothing in Mathlib, tells an irrational algebraic number apart from a transcendental one for a series with only quadratically spaced gaps. Liouville's criterion does not apply here, because the gaps grow too slowly. The only step that excludes "algebraic irrational" is the conjecture, applied to the machine built in steps 1 to 3. The result does not imply the hypothesis: it is a statement about one family of numbers.

```lean
def Result : Prop :=
  ∀ b : ℕ, 2 ≤ b →
    Transcendental ℚ (∑' k : ℕ, (1 : ℝ) / (b : ℝ) ^ ((k + 1) * (k + 2) / 2))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English claim says the same thing as `Result`. Since (k+1)(k+2)/2 runs over the triangular numbers 1, 3, 6, 10, …, the sum is b^-1 + b^-3 + b^-6 + …, and the claim is that it is transcendental for every integer b ≥ 2. Nothing is added.
- **From wild: NO, because the result is already a theorem without the hypothesis.** Set q = 1/b. Then x_b = Σ_{m≥1} q^{m(m+1)/2} = Σ_{m≥0} q^{m(m+1)/2} − 1. This is a half-theta series. From θ₂(q) = 2q^{1/4} Σ_{n≥0} q^{n(n+1)}, substituting q^{1/2} for q gives Σ_{m≥0} q^{m(m+1)/2} = θ₂(q^{1/2}) / (2q^{1/8}).
  - q^{1/2} = b^{-1/2} and q^{1/8} are algebraic, with 0 < q^{1/2} < 1.
  - Nesterenko's 1996 theorem, in Bertrand's corollary (Ramanujan J., 1997), says θ₂, θ₃ and θ₄ take transcendental values at algebraic points 0 < |α| < 1. So θ₂(b^{-1/2}) is transcendental.
  - Dividing by the algebraic number 2q^{1/8} and subtracting 1 keeps it transcendental, so x_b is transcendental.
  - The Tschakaloff-series literature also notes that Nesterenko's theorem gives transcendence of these "half theta" series for algebraic q.
- **Why this sinks the submission:** Using Hartmanis–Stearns here is a long detour to a known fact. The submission's own "why the hypothesis is needed" section is wrong: it says nothing known separates algebraic from transcendental for quadratic gaps, but modular and theta-function transcendence theory does exactly that. Liouville's criterion doesn't apply, but Nesterenko–Bertrand does.
- **What remains:** The machine construction is correct but routine. Lacunary sequences like this are standard real-time examples. It doesn't make the result new.
- **Caveat:** I checked the theta identity by hand. The searches didn't turn up a source stating the triangular-number case word for word, so confirm the exponent conventions against Bertrand's paper or Waldschmidt's survey before citing.
- **Search:** "transcendence sum q^{n(n+1)/2} triangular numbers algebraic q theta Nesterenko Bertrand"

Sources:
- [Duverney–Nishioka–Nishioka–Shiokawa, Proc. Japan Acad. (Project Euclid)](https://projecteuclid.org/download/pdf_1/euclid.pja/1195510210)
- [Waldschmidt, IMPA 2010 course notes](https://www.imj-prg.fr/~michel.waldschmidt/articles/pdf/IMPA2010Cours21.pdf)
- [Waldschmidt, CNTA5 survey](https://www.imj-prg.fr/~michel.waldschmidt/articles/pdf/CNTA5.pdf)
- [On arithmetic properties of values of theta-constants (FPM 2005)](https://geodesic.mathdoc.fr/item/FPM_2005_11_6_a10)
- [FPM abstract page](https://emis.univie.ac.at/journals/FPM/eng/k05/k056/k05610h.htm)
- [Linear independence of certain numbers in base b (arXiv 2205.15601)](https://arxiv.org/pdf/2205.15601)
- [Words and Transcendence (arXiv 0908.4034)](https://arxiv.org/pdf/0908.4034)
