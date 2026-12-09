# The lonely runner conjecture gives a uniform bound on how far multiples of finitely many reals can stay from the integers

- Hypothesis: #63 Lonely runner conjecture ([file](../../hypotheses/063-lonely-runner-conjecture.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [063-the-lonely-runner-conjecture-gives-a-uniform-bound-on-how-fa-try1.lean](063-the-lonely-runner-conjecture-gives-a-uniform-bound-on-how-fa-try1.lean)

## Result
Take any n real numbers v₁, …, vₙ. Repeats are allowed, and so are signs and zeros. Then there is a single real number t such that, for every i with vᵢ ≠ 0, the product t·vᵢ is at distance at least 1/(n+1) from the nearest integer:

|t·vᵢ − round(t·vᵢ)| ≥ 1/(n+1).

So one dilation pushes all the nonzero numbers far from ℤ at the same time, with a bound that depends only on how many numbers there are.

## How it follows from the hypothesis
1. **Runner at speed 0.** Its position at time t is the origin of the circle. Its arc distance to a runner of speed x is the norm of the class of t·x in ℝ/ℤ. This is |t·x − round(t·x)| (lemma `dist_runner_zero`).
2. **Make the speeds distinct.** Let S be the set {0} ∪ {v₁, …, vₙ}. Duplicates and zeros collapse, so S has m distinct reals with 1 ≤ m ≤ n+1. List S as m runners through a bijection Fin m ≃ S. These speeds are pairwise distinct, so the injectivity premise holds.
3. **Apply the hypothesis.** Use it with k = m, these speeds, and the speed-0 runner as the lonely one. This gives a time t at which every other runner is at arc distance at least 1/m from that runner.
4. **Read off each vᵢ.** If vᵢ ≠ 0, then vᵢ is one of the other runners. By step 1, |t·vᵢ − round(t·vᵢ)| ≥ 1/m.
5. **Change the bound.** Since 0 < m ≤ n+1, we have 1/m ≥ 1/(n+1).

## Why the hypothesis is needed
The Result has the same strength as the lonely runner conjecture itself. Take n distinct nonzero reals. They form a configuration with n+1 runners, one of them at speed 0. For that configuration, the Result is exactly the conjecture's claim for the stationary runner. So proving the Result outright would settle cases of the conjecture that are open, including every case beyond the small number of runners known today. Steps 2 to 5 handle repeated values, zeros and signs, and these do not change the difficulty. The proof only reaches the bound 1/(n+1) through the solitude time the hypothesis supplies.

```lean
/-- Simultaneous anti-approximation: for any `n` reals there is one dilation `t` such that
every nonzero `t * v i` lies at distance at least `1/(n+1)` from the nearest integer. -/
def Result : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ), ∃ t : ℝ, ∀ i : Fin n, v i ≠ 0 →
    (1 : ℝ) / ((n : ℝ) + 1) ≤ |t * v i - (round (t * v i) : ℝ)|
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: 
- **Match:** The English matches the Lean `Result`. It says one t exists for all n reals, the bound is only required where vᵢ ≠ 0, and repeats and zeros are allowed. It does not claim more than that. One small point: if every vᵢ is 0 (or n = 0), the statement is trivially true. The English makes no false claim about that case.
- **From wild: no.** The `Result` is the standard "view-obstruction" / stationary-runner form of the lonely runner conjecture. That form says: for any n nonzero reals there is a t with ‖t·vᵢ‖ ≥ 1/(n+1) for every i. The literature states this as the conjecture itself (for example, Conjecture A in several arXiv papers) or as an equivalent of it. Step 2 only makes the speeds distinct and adds the zero runner. Step 5 only weakens 1/m to 1/(n+1). The write-up's own "Why the hypothesis is needed" section admits the Result "has the same strength as the lonely runner conjecture itself." In other words, it is the hypothesis restated, specialised to the stationary runner by shifting the frame. The reduction used (subtract the lonely runner's speed so it sits at the origin) is folklore and appears in Wikipedia, MathWorld and every survey. Nothing new is derived from the wild hypothesis.
- **Novelty: known.** The exact statement with 1/(n+1) and nearest-integer distance appears in the sources below. The integer-speed reduction (Bohman–Holzman–Kleitman) and the open status for n ≥ 7 are also standard.
- **Verdict:** Not worth keeping. It is a restatement of the conjecture, not a consequence of it.

Sources:
- [Wikipedia: Lonely runner conjecture](https://en.wikipedia.org/wiki/Lonely_runner_conjecture)
- [MathWorld: Lonely Runner Conjecture](https://mathworld.wolfram.com/LonelyRunnerConjecture.html)
- [Perarnau–Serra / survey, arXiv:1211.2482](https://arxiv.org/pdf/1211.2482)
- [The structure of Lonely Runner spectra, arXiv:2304.01462](https://arxiv.org/pdf/2304.01462)
- [A few more Lonely Runners, arXiv:2211.08749](https://arxiv.org/pdf/2211.08749)
- [arXiv:2409.20160](https://www.arxiv.org/pdf/2409.20160)
- [arXiv:2411.06903](https://arxiv.org/pdf/2411.06903)
