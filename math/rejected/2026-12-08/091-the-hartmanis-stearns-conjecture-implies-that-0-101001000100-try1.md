# The Hartmanis-Stearns conjecture implies that 0.1010010001000010..._2 is transcendental

- Hypothesis: #91 Hartmanis-Stearns conjecture ([file](../../hypotheses/091-hartmanis-stearns-conjecture.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [091-the-hartmanis-stearns-conjecture-implies-that-0-101001000100-try1.lean](091-the-hartmanis-stearns-conjecture-implies-that-0-101001000100-try1.lean)

## Result

Let θ be the real number whose binary digits are 0.1010010001000010..._2. The ones are separated by runs of 1, 2, 3, 4, ... zeros. Put another way, digit n (counting from 0 after the binary point) is 1 exactly when 2n = k(k+3) for some k. So θ = Σ_{j≥1} 2^{-j(j+1)/2}.

**Result:** θ is transcendental over ℚ.

## How it follows from the hypothesis

1. **The machine.** It has two stacks over the one-letter alphabet `Unit` and one label. Its state is a pair: a flag saying which stack is the source, and the current output bit. Each step pops the source stack.
   - If the pop succeeds, the machine pushes one letter onto the other stack and prints 0.
   - If the source stack was empty, it pushes one letter onto the other stack, prints 1, and swaps which stack is the source.
   
   Every statement ends in `goto`, so the machine never halts.
2. **One step at a time** (`wstep_pos`, `wstep_zero`). Write `cfgOf s o a b` for the configuration where the source stack holds `a` letters and the other holds `b`. A step sends `cfgOf s o (a+1) b` to `cfgOf s false a (b+1)`, and sends `cfgOf s o 0 b` to `cfgOf (!s) true (b+1) 0`. By induction, every configuration on the run has this form (`traj_form`), and each step is `some` of the next one (`traj_step`).
3. **Phases** (`rt_run`, `rt_start`, `rt_phase`). Let stT k = k(k+1)/2. At time stT k the source stack holds k letters and the other is empty. The next k digits are 0, the digit after them is 1, and then the next phase starts with k+1 letters.
4. **Which digits are 1** (`rt_cover`, `rt_not_peak`, `tri_iff`, `dig_val`). Every n can be written uniquely as stT k + i with i ≤ k. Digit n is 1 exactly when i = k. Since 2(stT k + k) = k(k+3), the machine's digits are exactly `triDigit`. So θ is computable in real time in base 2.
5. **θ lies in [0, 1)** (`main`). θ ≥ 0 because every term is nonnegative. θ ≤ 1 by comparing with a geometric series, and θ ≠ 1 because θ is irrational (step 6). So `Int.fract θ = θ`, and the digit sum converges to `Int.fract θ` as the definition requires.
6. **θ is irrational** (`irr_of_runs`). This holds for any 0/1 digit sequence that has, for every L, a run of L zeros followed by a 1. Suppose θ = p/q.
   - By induction on N, q·2^N·(θ − first N digits) is an integer.
   - Take L = q, and N where a run of L zeros starts. The tail t after position N is positive, because of the 1 at position N+L.
   - The tail also satisfies t ≤ 2^{-(N+L)}, by comparison with a geometric series.
   - So the integer q·2^N·t is strictly between 0 and q/2^q < 1, which is impossible.
7. **Conclusion.** θ is computable in real time in base 2 and is not rational, so the hypothesis says it is transcendental.

## Why the hypothesis is needed

θ is a lacunary series whose gaps grow only linearly, so θ is not a Liouville number and Liouville-type arguments do not prove it transcendental. Its transcendence is a statement about values of theta-type series. The only route I know of goes through deep results in the line of Nesterenko's work on modular functions, and none of that is in Mathlib. Everything else in the argument is elementary: building the machine, identifying its digits, and proving θ irrational. The hypothesis is exactly the step that turns "irrational and printable in real time" into "transcendental".

```lean
open Classical in
/-- The `n`-th binary digit of `theta`: it is `1` exactly when `2n = k(k+3)` for some `k`,
i.e. at positions `0, 2, 5, 9, 14, ...`. -/
noncomputable def triDigit (n : ℕ) : ℕ := if ∃ k : ℕ, 2 * n = k * (k + 3) then 1 else 0

/-- `theta = 0.1010010001000010..._2 = Σ_{j ≥ 1} 2^(-j(j+1)/2)`. -/
noncomputable def theta : ℝ := ∑' n : ℕ, (triDigit n : ℝ) / 2 ^ (n + 1)

def Result : Prop := Transcendental ℚ theta
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** `Result` says exactly that θ = Σ_{j≥1} 2^{−j(j+1)/2} is transcendental over ℚ, and the English claims the same. The "implies" wording only describes the Lean implication. The formalisation of real time (a TM2 multi-stack machine that outputs one digit per step) is reasonable and not the issue.
- **From the wild part: no, because the result is already known.** In Nesterenko's 1996 theorem on modular functions, π, e^π and Γ(1/4) are the standard example. The same theorem also gives the transcendence of the theta constants θ₂, θ₃ and θ₄ at algebraic q with 0 < |q| < 1. Duverney, Ke. Nishioka, Ku. Nishioka and Shiokawa (1997, "Transcendence of Jacobi's theta series") and Bertrand (1997) derived this from it.
  - θ is such a value: Σ_{n≥0} q^{n(n+1)/2} = θ₂(q^{1/2}) / (2q^{1/8}). Take q = 1/2, so q^{1/2} = 2^{−1/2} is algebraic. θ is this sum minus 1, so θ is an algebraic number times a transcendental one, minus 1, and is therefore transcendental.
  - I worked out this reduction to θ₂ myself; my search did not find a paper that states it for this particular sum.
  - The submission's own "Why the hypothesis is needed" section says the result is reachable via Nesterenko. The conjecture is only standing in for a known theorem that Mathlib lacks.
  - What the proof actually contributes is elementary: building the counter machine and proving θ irrational. It is a correct exercise, but it uses the hypothesis only as a black box at one point and produces no new mathematical consequence.
- **Novelty: known.** Transcendence of lacunary theta-type values like this one is classical after Nesterenko (1996) and Duverney–Nishioka–Nishioka–Shiokawa (1997). It is also the standard way to show that the Hartmanis–Stearns conjecture fits known cases: many real-time computable numbers are already proven transcendental.
- **Search.** I ran one search: "transcendence of sum 2^{-n(n+1)/2} triangular numbers lacunary series Nesterenko theta". It found the Nesterenko-based theta results and the squares case Σ α^{n²} (Bertrand; Duverney), and OEIS A319015 (Σ 1/2^{k²} written via θ₃(1/2)). It did not find the triangular sum stated directly, so the θ₂ step above rests on my own reasoning.
- **Verdict.** Not worth keeping. The result is a known theorem, and the hypothesis is used only as a substitute for it.

Sources:
- [Zudilin, Some transcendence results from a harmless irrationality theorem (arXiv:1310.7289)](https://arxiv.org/pdf/1310.7289)
- [OEIS A319015](https://oeis.org/A319015/internal)
- [Yuri Nesterenko (Wikipedia)](https://en.wikipedia.org/wiki/Yuri_Nesterenko_(mathematician))
- [arXiv math/0506086](https://arxiv.org/pdf/math/0506086)
- [RIMS Kôkyûroku 1060-10](https://www.kurims.kyoto-u.ac.jp/%7Ekyodo/kokyuroku/contents/pdf/1060-10.pdf)
