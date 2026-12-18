# Fluctuating dark energy has a fixed one-sided floor, reached with probability exactly e^{-V}

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [060-fluctuating-dark-energy-has-a-fixed-one-sided-floor-reached-try1.lean](060-fluctuating-dark-energy-has-a-fixed-one-sided-floor-reached-try1.lean)

## Result

For any world satisfying the hypothesis, there is one nonzero constant `c` that works at every epoch `k`:

- **(a) Floor.** Almost surely `ρ_Λ(k)/c ≤ 1`. The dark energy can never move past the value `c` on that side, whatever the epoch.
- **(b) Floor probability.** The dark energy equals `c` exactly with probability `e^{-V_k}`, where `V_k` is the 4-volume of the causal past.

Fluctuations in the other direction are unbounded. So the noise is asymmetric: it has a hard, epoch-independent wall on one side. Because `V_k` grows like `t^4`, the chance of touching the wall dies off doubly exponentially in cosmic time.

## How it follows from the hypothesis

1. Take the coupling `α ≠ 0` from part (1) of the hypothesis and set `c = -α`.
2. Rewrite `(N - V)/V` as `N/V - 1`. Then a.s. `ρ_Λ/(-α) = 1 - N/V`. Since `N` counts atoms, `N ≥ 0`, so `ρ_Λ/c ≤ 1` almost surely. This gives (a).
3. `α(N/V - 1) = -α` holds iff `α·N/V = 0`. Since `α ≠ 0` and `V > 0`, that holds iff `N = 0` (lemma `key`).
4. `N = cnt k ω = 0` holds iff every shell `0..k` is empty, since a sum of naturals vanishes only if each term does. So `{ρ_Λ = c}` agrees almost everywhere with the empty-past cylinder set (`hae'`, `hset`).
5. By the Poisson law, the cylinder has probability `∏ e^{-dV_i}`, which equals `e^{-Σ dV_i}`. The shell volumes telescope, `Σ_{i≤k} dV_i = V_k` (`sum_dV`), so the probability is `e^{-V_k}` (`prod_zero`). This gives (b).

## Why the hypothesis is needed

Take the world `W0`, which has the same Poisson sprinkling but zero dark energy. For any `c ≠ 0`, the event `{ρ_Λ = c}` is empty, so its probability is 0. But `e^{-V_0} > 0`, so Result fails there. The floor and its exact probability come only from the claim that dark energy is `α` times the Poisson atom-count fluctuation.

```lean
open MeasureTheory

/-- There is a single nonzero floor value `c` for the dark energy, valid at all epochs:
almost surely `rhoL k / c ≤ 1`, and the floor is hit with probability exactly `exp (-V k)`. -/
def Result (w : World) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ ∀ k, (∀ᵐ ω ∂w.P, w.rhoL k ω / c ≤ 1) ∧
    w.P {ω | w.rhoL k ω = c} = ENNReal.ofReal (Real.exp (-w.V k))
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails.** Result says only two things: there is a c ≠ 0 with ρΛ/c ≤ 1 almost surely, and P(ρΛ = c) = e^{−V_k}. The English summary goes further in two places:
  - "Fluctuations in the other direction are unbounded." Result does not state this, and nothing in it proves it.
  - "The chance of touching the wall dies off doubly exponentially in cosmic time." This is not in Result, and it is wrong. With V ~ t⁴, e^{−V} ~ e^{−t⁴}, which is not doubly exponential. (Over the discrete epochs used in the witness, t_k = 2^{k+1}, it is doubly exponential in the index k, not in time.)
- **FROM_WILD fails.** The proof uses only clause (1): ρΛ = α(N − V)/V almost surely. Clauses (2) and (3) are never used; (2) is the "comparable to ambient density" claim and (3) is the "changes sign" claim. Once ρΛ is written as a rescaled Poisson count, the rest is textbook fact:
  - N ≥ 0, so ρΛ ≥ −α (or ≤ −α when α < 0). This is the "floor."
  - The floor is hit only when N = 0, and P(N = 0) = e^{−V} is the standard Poisson void probability. The telescoping sum of shell volumes is just how the model is set up.

  This is a special case of the modelling assumption plus a basic probability fact. It says nothing about the wild content: that dark energy is everpresent and tracks matter.
- **It is also physically empty.** V is a 4-volume in Planck units, about 10^{240} today, so e^{−V} is effectively 0. The bound ρΛ ≥ −α corresponds to an empty causal past, and the model's own r.m.s. scale is α/√V, which is about 10^{120} times smaller than α. The floor never constrains anything observable.
- **Searches and sources.** Searching for Sorkin's fluctuating Λ with a Poisson lower bound and void probability found the standard picture: δN ~ √N and Λ ~ ±1/√V, with mean zero (Sorkin, [hep-th/0309009-style review, arXiv 0710.1675](https://www.arxiv.org/pdf/0710.1675); [ADGS 2002, astro-ph/0209274](https://arxiv.org/pdf/astro-ph/0209274v1.pdf); [Everpresent Λ II, 1210.2589](https://arxiv.org/pdf/1210.2589); [hep-th/0603057](https://arxiv.org/pdf/hep-th/0603057); [Sorkin review 1903.11544](https://arxiv.org/pdf/1903.11544)). The search did not turn up a paper that states this exact floor. I'm still marking it KNOWN because P(N = 0) = e^{−V} is the defining void probability of any Poisson process, and the floor is immediate from N ≥ 0.
- **Verdict:** don't keep it. The math is trivial, it doesn't use the wild part of the hypothesis, and the English overclaims.
