# Under Hartmanis-Stearns, the sum of b^(-k(k+1)/2) over k ≥ 1 is transcendental

- Hypothesis: #91 Hartmanis-Stearns conjecture ([file](../../hypotheses/091-hartmanis-stearns-conjecture.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [091-under-hartmanis-stearns-the-sum-of-b-k-k-1-2-over-k-1-is-tra-try1.lean](091-under-hartmanis-stearns-the-sum-of-b-k-k-1-2-over-k-1-is-tra-try1.lean)

## Result
For every integer base b ≥ 2, the real number

  b^(-1) + b^(-3) + b^(-6) + b^(-10) + ... = Σ_{k ≥ 0} b^(-(k+1)(k+2)/2)

is transcendental. This is a sum over b raised to minus the triangular numbers, a theta-type series.

## How it follows from the hypothesis
1. **A two-stack machine.** Each step pops one cell from the "source" stack and pushes one onto the other, printing 0. When the source is empty, it pushes one extra cell, prints 1 and swaps the two stacks' roles (`rtMachine`, `rtCfg`, `step_succ`, `step_zero`, `step_gen`).
2. **Its run.** Its abstract state is (source flag, source size, destination size), updated by `rtNext`. The real `TM2` configurations `runCfg n` start at the empty configuration (`run_zero`) and follow `rtNext` one step at a time (`run_step`). So the digit sequence `rtDigit` is computed in real time (`rt_seq`).
3. **Where the 1s are.** Let tp 0 = 0 and tp (k+1) = tp k + 1 + (k+1). At time tp k the state is (s, 0, k) (`st_p`). For i ≤ k+1, time tp k + 1 + i has state (!s, k+1-i, i) (`st_mid`). So the digit is 1 at each tp k (`digit_p`) and 0 at every time strictly between tp k and tp (k+1) (`digit_mid`, `cover`, `digit_zero_of_not_range`).
4. **Reindexing.** tp k + 1 = (k+1)(k+2)/2 (`tp_tri`) and tp is injective. So the digit series Σ d_n b^-(n+1) has the same sum y as the triangular series (`hasSum_tri`).
5. **0 ≤ y < 1**, so Int.fract y = y. This uses digit 1 = 0 and comparison with Σ (1/2)^(n+1) = 1. Hence y is real-time computable in base b, and the Hypothesis gives: y is rational or transcendental.
6. **y is irrational** (`irr_of_gaps`). Suppose q·y = m with q > 0. Pick G with 2q < b^G, and take the run of G zeros right after t = tp G.
   - b^(t+1) times the partial sum up to t is a natural number N (`scaled_partial_int`).
   - The tail after the zero run, T, is positive, because a 1 comes later.
   - T ≤ 2·b^-(t+G+2), by comparison with a geometric series.
   - So the integer m·b^(t+1) - q·N equals q·b^(t+1)·T, which lies strictly between 0 and 1. That is impossible.
7. Step 5 leaves only "transcendental".

## Why the hypothesis is needed
Mathlib proves transcendence only for Liouville-type numbers, whose digits have gaps that grow faster than any power. Here the gaps between nonzero digits grow only linearly, so Liouville's criterion does not apply. The known unconditional proofs for theta-type series rely on deep results about modular functions, none of which are in Mathlib. In this argument, the rational-or-transcendental dichotomy comes only from the Hypothesis, applied to a number that steps 1 to 4 show a two-stack machine prints in real time. Irrationality (step 6) is elementary and proved directly.

```lean
def Result : Prop :=
  ∀ b : ℕ, 2 ≤ b → Transcendental ℚ (∑' k : ℕ, (1 : ℝ) / (b : ℝ) ^ ((k + 1) * (k + 2) / 2))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** Result says that for every b ≥ 2, Σ_{k≥0} b^{-(k+1)(k+2)/2} = Σ_{k≥1} b^{-k(k+1)/2} is transcendental. The English claim says exactly this and nothing more.
- **From wild: no.** Result is already a known theorem with no hypothesis needed. The series is a theta value: Σ_{n≥0} q^{n(n+1)/2} = q^{-1/8}·θ₂(q^{1/2})/2. Nesterenko's 1996 theorem on modular functions implies that such values are transcendental at algebraic q with 0<|q|<1. Bertrand (1997) and Duverney, Ke. Nishioka, Ku. Nishioka and Shiokawa (1998) state this explicitly, including Liouville–Fredholm-type sums over triangular exponents. A source found in the search says 1 − Σ 3^{-n(n+1)/2} is transcendental "as a consequence of Nesterenko". That is the base-3 case of Result.
- **How the hypothesis is used.** It is applied once, to a single number: build a two-stack machine that prints the number in real time, prove it irrational by elementary means, then use the conjecture's dichotomy to rule out "algebraic". This is the standard way to read off a corollary of Hartmanis–Stearns, and it says nothing new about the conjecture. The note "the known proofs aren't in Mathlib" is about what Mathlib can formalize, not about mathematics. Lean got a conditional proof of a theorem that is already proved unconditionally.
- **Verdict.** Not worth keeping. It is a decorative instance of the conjecture, and the conclusion is already known without it.
- **Searches.** One web search: transcendence of Σ q^{n(n+1)/2} with triangular exponents, Nesterenko, Duverney, Nishioka. Relevant results:
  - [Words and Transcendence (arXiv 0908.4034)](https://arxiv.org/pdf/0908.4034)
  - [arXiv math/0506086](https://arxiv.org/abs/math/0506086)
  - [Linear independence in base-b (arXiv 2205.15601)](https://arxiv.org/pdf/2205.15601)
  - [RIMS Kokyuroku 1060-10](https://www.kurims.kyoto-u.ac.jp/%7Ekyodo/kokyuroku/contents/pdf/1060-10.pdf)
  - [RIMS Kokyuroku 1319-6](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1319-6.pdf)
  - [uOttawa thesis on lacunary series](https://ruor.uottawa.ca/bitstreams/e009c486-7719-42e0-a503-aab1cb7e6d43/download)
  - [Glasgow Math J., on the transcendence of some infinite series](https://www.cambridge.org/core/journals/glasgow-mathematical-journal/article/on-the-transcendence-of-some-infinite-series/1A83755EA03D3990C8C3C9068FC28964)
