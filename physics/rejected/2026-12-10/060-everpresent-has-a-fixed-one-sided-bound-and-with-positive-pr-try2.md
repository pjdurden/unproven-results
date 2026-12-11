# Everpresent Λ has a fixed one-sided bound, and with positive probability it sits exactly on that bound for any finite stretch of history

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [060-everpresent-has-a-fixed-one-sided-bound-and-with-positive-pr-try2.lean](060-everpresent-has-a-fixed-one-sided-bound-and-with-positive-pr-try2.lean)

## Result

Suppose dark energy is the causal-set Poisson fluctuation of the hypothesis. Then there is one nonzero value L, the same at every cosmic epoch, with two properties:

1. **A hard one-sided bound.** Almost surely, at every epoch, the dark energy never goes past L in the direction of L. Formally L·ρ_Λ ≤ L², which means ρ_Λ ≥ L when L < 0 and ρ_Λ ≤ L when L > 0. In the other direction ρ_Λ has no bound. So the fluctuations are lopsided: one sign is capped by a constant that never changes over cosmic history.
2. **The bound is reached and held.** For every k, there is positive probability that the dark energy equals exactly L at every one of the epochs 0, 1, ..., k.

So a perfectly constant, nonzero cosmological constant over any finite observed stretch of history is a positive-probability outcome of the model. That constant is also the extreme value the dark energy can take on its capped side.

## How it follows from the hypothesis

1. Take the coupling α ≠ 0 from the hypothesis and set L = -α. This is nonzero.
2. By clause (1), almost surely ρ_Λ(k) = α·x, where x = (N_k - V_k)/V_k. Here N_k is the number of spacetime atoms in the causal past at epoch k, and V_k is its volume.
3. N_k is a count, so N_k ≥ 0. Since V_k > 0, this gives x ≥ -1. Then L·ρ_Λ = -α²x ≤ α² = L², because α²(x+1) ≥ 0. This is the one-sided bound.
4. Clause (1) holds at each epoch, and there are countably many epochs. So it holds almost surely at all epochs at once (`ae_all_iff`). The set where it fails has measure zero.
5. Each shell volume dV_i is positive because the causal pasts grow. Take the cylinder Z of histories with no atoms in any of the shells 0..k. By `law`, P(Z) is a product of Poisson masses e^{-dV_i}, which is positive.
6. On Z, the past at each epoch j ≤ k is empty, so N_j = 0 and x = -1. Wherever clause (1) holds, ρ_Λ(j) = -α = L at every j ≤ k. So Z is contained in {ρ_Λ = L at all epochs up to k} together with a null set. That gives P(ρ_Λ = L at all epochs up to k) ≥ P(Z) > 0.

## Why the hypothesis is needed

The bound and the "frozen" value both come from two facts together. First, dark energy is a fixed multiple of (N - V)/V, a relative count fluctuation, which is bounded below by -1 because there cannot be a negative number of atoms. Second, the Poisson law gives positive probability to an empty causal past. Without these, nothing forces ρ_Λ to take any particular nonzero value with positive probability.

The world W0 shows this. It has the same FRW history and the same Poisson sprinkling, but ρ_Λ ≡ 0. There, the event {ρ_Λ(0) = L} is empty for every L ≠ 0, so the Result fails.

```lean
/-- There is one nonzero value `L`, common to all epochs, such that
(a) almost surely the dark energy never passes `L` in the direction of `L`
    (`L * rhoL ≤ L^2`, i.e. a one-sided bound fixed for all of cosmic history), and
(b) for every `k`, with positive probability the dark energy equals exactly `L`
    at every epoch `0, …, k`. -/
def Result (w : World) : Prop :=
  ∃ L : ℝ, L ≠ 0 ∧
    (∀ k, ∀ᵐ ω ∂w.P, L * w.rhoL k ω ≤ L ^ 2) ∧
    (∀ k, 0 < w.P {ω | ∀ j ∈ Finset.range (k + 1), w.rhoL j ω = L})
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH:** Most of the English follows Result. Clause (a) is stated for each k; because there are countably many epochs, that is the same as "almost surely at every epoch". Clause (b) matches the statement about all epochs 0..k. Calling L "the extreme value" also follows from (a) and (b) together. But the English adds things Result does not say:
  - "In the other direction ρ_Λ has no bound" is not part of Result.
  - The physical reading, that the fluctuations are "lopsided" and a "perfectly constant nonzero cosmological constant" can be observed, goes beyond the formal statement.
  These additions mean the English claims more than Result, so MATCH is NO.
- **FROM_WILD:** The proof only uses clause (1), the definition ρ_Λ = α(N−V)/V. It then needs just two facts:
  - Counts are never negative, N ≥ 0, so (N−V)/V ≥ −1.
  - Under the Poisson law, an empty region has positive probability, e^{−V} > 0.
  So the "bound" is just the floor x ≥ −1 of a relative count, multiplied by the coupling. The "frozen" event is an empty causal past, a basic Poisson fact. Clauses (2) and (3), which are the wild content ("always comparable to ρ_M", "changes sign"), are never used. The result is an instantiation of the model's defining formula, not a consequence of the physics claim.
- **Physically empty:** Under the World's own scaling, V_k ~ t⁴ in Planck units. At the present epoch, V ~ 10²⁴⁴, so the "positive probability" is about exp(−10²⁴⁴). An empty causal past also means no universe at all, not a constant Λ. In the real model the bound ρ_Λ ≥ −α sits about √V standard deviations from typical values (r.m.s. α/√V), so it says nothing observable. The W0 counterexample only shows that ρ_Λ ≡ 0 breaks the result, which is trivial.
- **Novelty:** I ran one search on Everpresent Λ, lower bounds and the probability of an empty causal past. It turned up the original paper and later reviews of the model, but no explicit statement of this bound or of the "frozen Λ" outcome. The statement is mathematically trivial (P(N=0) = e^{−V} and N ≥ 0) and is probably not written down because it is uninteresting, not because it is new. Not worth keeping.
- Sources: [Everpresent Λ (astro-ph/0209274)](https://arxiv.org/abs/astro-ph/0209274), [ar5iv version](https://ar5iv.arxiv.org/html/astro-ph/0209274), [Aspects of Everpresent Λ I (2304.03819)](https://arxiv.org/pdf/2304.03819), [Sorkin 0710.1675](https://www.arxiv.org/pdf/0710.1675), [Ahmed–Sorkin II (1210.2589)](https://pdf.arxiv.org/pdf/1210.2589), [2407.03395](https://export.arxiv.org/pdf/2407.03395)
