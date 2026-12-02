# Under Hartmanis–Stearns, the triangular-number series ∑ b^(−(k+1)(k+2)/2) is transcendental

- Hypothesis: #91 Hartmanis-Stearns conjecture ([file](../../hypotheses/091-hartmanis-stearns-conjecture.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [091-under-hartmanis-stearns-the-triangular-number-series-b-k-1-k-try1.lean](091-under-hartmanis-stearns-the-triangular-number-series-b-k-1-k-try1.lean)

## Result
For every base b ≥ 2, the real number

x_b = ∑_{k≥0} b^{−(k+1)(k+2)/2} = 0.1010010001000010…  (in base b)

is transcendental over ℚ. Its base-b digits are 1 exactly at the triangular positions 1, 3, 6, 10, …, and 0 everywhere else. For b = 10 this is the textbook irrational number 0.1010010001000010…. So under the hypothesis, this standard example of an irrational number is also transcendental.

## How it follows from the hypothesis
1. **Triangular arithmetic.** Let `triExp k = (k+1)(k+2)/2`. Then `triExp (k+1) = triExp k + (k+2)`. So `triExp` is strictly increasing, `2k+1 ≤ triExp k`, and the gap estimate `triExp n + (n+1) + j ≤ triExp (n+1+j)` holds.
2. **An irrationality criterion.** Suppose that for every ε > 0 there are N and an integer z with 0 < bᴺx − z < ε. Then x is irrational. If x = p/q, then q(bᴺx − z) is an integer lying strictly between 0 and 1, which is impossible.
3. **x_b meets the criterion.** Put r = 1/b and N = triExp n. Split the series after n+1 terms. Multiplied by bᴺ, the head becomes an integer z. The tail becomes ∑ⱼ r^{triExp(j+n+1) − N}. This is positive and, by the gap estimate, at most 2r^{n+1}, which tends to 0. So x_b is irrational.
4. **A real-time machine.** The machine is a two-stack `Turing.TM2` machine with stack alphabet `Unit`, one label, and internal state (direction, output bit). At each step it pops from one stack and pushes onto the other. When the stack it pops from is empty, it prints 1 and reverses direction. Otherwise it prints 0. Its configurations follow an abstract system `astep` on (dir, bit, p, q), and `step_cfgOf` shows that each machine step matches one `astep` step.
5. **Phase analysis.** By induction on time, step t+1 is either the start of phase k (t+1 = triExp k, output bit 1, stacks holding k+1 and 0) or position i inside phase k (output bit 0). So the bit printed at step t+1 is 1 exactly when t+1 is a triangular number `triExp k` (`st_bit`).
6. **The digits sum to x_b.** Digit n is 1 exactly when n = triExp k − 1. Reindexing along this injective map (`Function.Injective.hasSum_iff`) shows that ∑ dₙ/b^{n+1} has sum x_b. Also 0 ≤ x_b < 1 (x_b is at most r/(1−r²) ≤ 2/3), so Int.fract x_b = x_b. Hence x_b is computable in real time in base b.
7. **Conclusion.** The hypothesis says x_b is rational or transcendental. Step 3 rules out rational, so x_b is transcendental.

## Why the hypothesis is needed
Without the hypothesis, steps 1 to 6 only show that x_b is irrational and computable in real time. To get transcendence, Mathlib's one general tool is Liouville's criterion. It does not apply here: the natural rational approximations (the partial sums, with denominator q = b^{T_n}) have error about q^{−T_{n+1}/T_n}, and that exponent tends to 1. Transcendence of lacunary theta-type series like this one needs deep transcendence theory that Mathlib does not have. In the proof, the hypothesis is the step that turns "irrational and computable in real time" into "transcendental".

```lean
/-- `triExp k = (k+1)(k+2)/2`, the `(k+1)`-st triangular number `1, 3, 6, 10, ...`. -/
def triExp (k : ℕ) : ℕ := (k + 1) * (k + 2) / 2

/-- The base-`b` number `0.1010010001000010...`: its digit `1`s sit exactly at the
triangular positions, i.e. `∑_{k ≥ 0} b^{-(k+1)(k+2)/2}`. -/
def triangularSum (b : ℕ) : ℝ := ∑' k : ℕ, (1 / (b : ℝ)) ^ triExp k

/-- For every base `b ≥ 2`, the triangular-digit number is transcendental. -/
def Result : Prop := ∀ b : ℕ, 2 ≤ b → Transcendental ℚ (triangularSum b)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** The English text says what the Lean `Result` says. `triExp k = (k+1)(k+2)/2`, `triangularSum b = ∑' k, b^{-triExp k}`, and the claim is transcendence over ℚ for every base b ≥ 2. The English also mentions irrationality and that the number can be computed in real time, but those are only steps in the proof. The headline claim is no stronger than the Lean statement.

**From the wild part.** No. The result is already known without the hypothesis, and the hypothesis only adds one instantiation step.
- **The result is a known theorem.** With q = 1/b, ∑_{k≥0} q^{(k+1)(k+2)/2} = ∑_{n≥1} q^{n(n+1)/2}. That is q^{-1/8}·θ₂(q^{1/2})/2 − 1, a value of a Jacobi theta function. The theta values at an algebraic nome 0<|q|<1 are known to be transcendental, even algebraically independent: Nesterenko (1996), Duverney–Nishioka–Nishioka–Shiokawa (Proc. Japan Acad. 1996), Bertrand (1997). Multiplying by an algebraic factor and subtracting 1 keeps it transcendental. The same family of results gives the better-known case ∑ b^{-n²}.
- **The "why the hypothesis is needed" section is wrong.** Mathlib lacks Nesterenko's theorem, but that is a gap in the library, not in the mathematics.
- **The real-time part is not new either.** A real-time machine for sparse 0/1 digit patterns like 0.101001000… is a textbook example. The hypothesis is applied once to this one explicit number, and the conclusion is something already known to be true. So it is a special case of the conjecture with no new consequence.

**Novelty.** Known. These are Nesterenko's and Bertrand's results on theta-function values, which cover θ₂ and so the triangular-number sum. I searched for the transcendence of ∑ q^{n(n+1)/2} via theta series, Nesterenko and Bertrand. No source I found states this exact triangular sum as a theorem. The θ₂ identity above is my own algebra, and I did not check the exact hypotheses on q in Nesterenko's or Bertrand's papers. The DNNS paper and the Tschakaloff-function paper below support it.

Verdict: not worth keeping. It is a single instance of the conjecture, and its conclusion is already an unconditional theorem.

Sources:
- [Duverney–Nishioka–Nishioka–Shiokawa, Proc. Japan Acad. 1996](https://projecteuclid.org/download/pdf_1/euclid.pja/1195510210)
- [arXiv math/0506086 (Tschakaloff function / Nesterenko)](https://arxiv.org/pdf/math/0506086)
- [Kyoto repository (argument a power of q follows from Nesterenko)](https://repository.kulib.kyoto-u.ac.jp/server/api/core/bitstreams/6268aba8-5104-456c-884f-15a539c7a88a/content)
- [RIMS Kokyuroku 1319-20 (Bertrand 1997, Nesterenko 1996 refs)](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1319-20.pdf)
- [ar5iv 0811.4287 (θ(q) transcendental for algebraic q)](https://ar5iv.arxiv.org/html/0811.4287)
- [Wikipedia: Hartmanis–Stearns conjecture](https://en.wikipedia.org/wiki/Hartmanis%E2%80%93Stearns_conjecture)
