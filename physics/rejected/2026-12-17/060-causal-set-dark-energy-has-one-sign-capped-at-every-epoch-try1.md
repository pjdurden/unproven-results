# Causal-set dark energy has one sign capped at every epoch

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [060-causal-set-dark-energy-has-one-sign-capped-at-every-epoch-try1.lean](060-causal-set-dark-energy-has-one-sign-capped-at-every-epoch-try1.lean)

## Result
The theorem `main` proves the following for every World that satisfies the hypothesis. There is a sign, fixed once for the whole cosmic history, such that dark energy of that sign never exceeds a fixed cap. For every pair of epochs j and k, almost surely: whenever `rhoL k` has that sign, `rhoL k ^ 2 ≤ 100 · rhoM j ^ 2 · V j`. Its size is therefore at most `10 · rhoM_j · √V_j`, and this holds for any choice of the reference epoch j, including the earliest one.

The fluctuating cosmological constant is therefore not symmetric noise. It can make arbitrarily large excursions in one direction. In the other direction it stays below a single constant, which the matter content and causal-past volume of any one epoch already determine.

## How it follows from the hypothesis
1. The hypothesis gives a coupling `α ≠ 0`. At every epoch k, almost surely, `rhoL k = α·x` with `x = (N − V_k)/V_k`, where N is the number of spacetime atoms in the causal past.
2. N is a count, so N ≥ 0. This gives `x ≥ −1` (lemma `frac_ge`): the Poisson fluctuation can never fall more than 100% below its mean, but it has no upper limit.
3. Take the sign opposite to α. Dark energy of that sign forces `x < 0`, since `α·x` would otherwise have α's sign. Combined with step 2, this gives `x ∈ [−1, 0)` and so `x² ≤ 1`. Then `rhoL² = α²x² ≤ α²` (lemma `sq_le_of`).
4. The comparability clause gives `α²/V_j ≤ 100·rhoM_j²` at every epoch j. This is the same as `α² ≤ 100·rhoM_j²·V_j` (`hcap`).
5. Chaining steps 3 and 4 gives the cap. If `α > 0`, the negative sign is capped (left disjunct). If `α < 0`, the positive sign is capped (right disjunct).

## Why the hypothesis is needed
`needs` builds a World `Wn` that keeps every structural field of the example worlds: the same FRW scaling, the same causal-past volumes and the same Poisson sprinkling law. Only its dark energy differs: it is −11 at epoch 0 and +11 at every later epoch. With reference epoch j = 0, the cap is `100·rhoM_0²·V_0 = 100`, but `11² = 121`.

- Epoch 0 breaks the bound on the negative side. Epoch 1 breaks it on the positive side.
- Both failures hold on the whole history space, and that space has positive probability.
- So neither disjunct of the Result holds in `Wn`.

The cap therefore does not come from the kinematics or the sprinkling alone. It comes from the hypothesis's claim that dark energy is exactly a scaled count of atoms, combined with the fact that a count cannot be negative.

```lean
open MeasureTheory

def Result (w : World) : Prop :=
  (∀ j k, ∀ᵐ ω ∂w.P, w.rhoL k ω < 0 →
      w.rhoL k ω ^ 2 ≤ 100 * w.rhoM j ^ 2 * w.V j) ∨
  (∀ j k, ∀ᵐ ω ∂w.P, 0 < w.rhoL k ω →
      w.rhoL k ω ^ 2 ≤ 100 * w.rhoM j ^ 2 * w.V j)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
**MATCH.** The core of the English claim matches `Result`. `Result` is a disjunction of two statements that each hold for all j and k, so the capped sign is fixed for the whole history. Each statement is a.e. in ω and bounds rhoL_k² by 100·rhoM_j²·V_j for any reference epoch j. The English text goes further than this in two places, which is why I answered NO:
- It says dark energy "can make arbitrarily large excursions in one direction." `Result` says nothing about the uncapped sign. Nothing proves it is unbounded, or even that it ever occurs.
- It calls the cap "a single constant, which … any one epoch already determine[s]" and says this means the constant "is not symmetric noise." `Result` only gives an upper bound on one side. It proves no asymmetry, because the other side could also be bounded.

**FROM_WILD.** The proof uses only two facts:
- A count is never negative, so (N−V)/V ≥ −1. Any Poisson variable is skewed this way, and that is textbook.
- Clause (2) is used only as the inequality α² ≤ 100·rhoM_j²·V_j.

Clause (3), the sign changes, is never used. Neither is anything specific to causal sets beyond N ∈ ℕ. Clause (1) stipulates that rhoL is an affine function of a non-negative random variable. The bound follows from that stipulation and from N ≥ 0, which is a property of the modelling setup, not from the physical content of the idea. So it is a near-restatement of "rhoL = α·x with x ≥ −1."

The result is also physically empty:
- Under the imposed FRW scaling, rhoM²·V is O(1), so the cap is a constant of order 100 (exactly 100 in the example world).
- The typical size of the fluctuation is |α|/√V ~ rhoM → 0. A cap of |α| is √V times the typical size, which is astronomically loose at late epochs.
- In Sorkin's actual heuristic, Λ ~ δV/V ~ ±1/√V with a sign that is essentially random. The skew from N ≥ 0 only matters when V is of order 1, i.e. Planck-scale pasts, where the model doesn't claim to apply.

The `needs` counterexample only shows that you must assume the linear form in N. It doesn't show anything non-trivial follows from it.

**NOVELTY.** I ran one search and found no paper stating this exact one-sided cap. The ingredients are standard: the Λ ~ 1/√V heuristic with a random sign and a slight positive bias, and Poisson skew. I'd call it trivial rather than new. Sources:
- [Ahmed, Dodelson, Greene, Sorkin (astro-ph/0209274)](https://arxiv.org/abs/astro-ph/0209274)
- [Barrow, A strong constraint on ever-present Λ (gr-qc/0612128)](https://arxiv.org/pdf/gr-qc/0612128)
- [Zwane, Afshordi, Sorkin, Everpresent Λ II (1210.2589)](https://arxiv.org/pdf/1210.2589)
- [On cosmological constant in Causal Set theory (0706.0041)](https://arxiv.org/pdf/0706.0041)
- [Topology change and the Gauss–Bonnet term in causal set theory (2611.06102)](https://arxiv.org/pdf/2611.06102)

**Verdict:** don't keep it.
