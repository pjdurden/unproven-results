# Causal-set dark energy is capped on one side by the matter scale at every epoch and unbounded on the other side

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [060-causal-set-dark-energy-is-capped-on-one-side-by-the-matter-s-try3.lean](060-causal-set-dark-energy-is-capped-on-one-side-by-the-matter-s-try3.lean)

## Result
Every world satisfying the hypothesis has a fixed sign σ = ±1 with two properties:

- **Hard cap.** For any two epochs j and k, almost surely σ ρ_Λ(j) ≤ 10 ρ_M(k) √V(k). In the capped direction, the dark energy at any epoch stays below the matter density at any other epoch multiplied by the square root of the causal-past 4-volume (Planck units), times 10.
- **No cap on the other side.** For every epoch k and every bound M, the probability that −σ ρ_Λ(k) > M is positive.

So the dark-energy fluctuations are not symmetric. The size of the excursions in one sign is bounded by one constant for all of cosmic history. In the opposite sign, excursions of any size have positive probability at every epoch.

## How it follows from the hypothesis
1. Clause (1) gives a coupling α ≠ 0 with ρ_Λ(k) = α (N_k − V_k)/V_k almost surely, where N_k is the number of atoms in the causal past. Choose σ so that σα = −|α|: σ = 1 if α < 0 and σ = −1 if α > 0.
2. Because N_k ≥ 0, the fluctuation x = (N_k − V_k)/V_k satisfies x ≥ −1 (`frac_ge`). This gives σ ρ_Λ = −|α| x ≤ |α| (`cap_le`). This bound does not depend on the epoch.
3. Clause (2) at an arbitrary epoch k gives α² ≤ 100 ρ_M(k)² V(k), so |α| ≤ 10 ρ_M(k) √V(k) (`abs_alpha_le`). Combining with step 2 at epoch j gives the cap across epochs, almost surely.
4. Unbounded side: for any M, pick a natural number n large enough that |α|(n − V_k)/V_k > M (`big_n`).
5. Take the cylinder of histories with ω_k = n and ω_i = 0 for i < k. The law gives it probability equal to a product of Poisson weights with positive shell volumes, so its probability is positive. On this cylinder N_k = n (`cnt_of_zero`). Wherever clause (1) holds there, −σ ρ_Λ(k) = |α|(n − V_k)/V_k > M.
6. The histories where clause (1) fails form a null set (`ae_iff`). So P(−σ ρ_Λ(k) > M) is at least the cylinder's probability, which is positive (`tail_pos`).

## Why the hypothesis is needed
In the world W0 the dark energy is identically zero. For M = 0, the event "−σ ρ_Λ(0) > 0" is empty, so the second part of Result fails. Each ingredient of the hypothesis has a role:

- The sign asymmetry comes from clause (1): the dark energy is an affine function of an atom count, and a count cannot be negative.
- Clause (2) turns the abstract bound |α| into the physical scale 10 ρ_M √V, and it does so at every epoch at once.
- The Poisson law, through clause (1), supplies arbitrarily large atom counts with positive probability.

```lean
open MeasureTheory

/-- One sign of the dark energy is almost surely capped, at every epoch `j`, by
`10 ρ_M(k) √V(k)` for every epoch `k`; the opposite sign exceeds any bound with
positive probability at every epoch. -/
def Result (w : World) : Prop :=
  ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
    (∀ j k : ℕ, ∀ᵐ ω ∂w.P, σ * w.rhoL j ω ≤ 10 * w.rhoM k * Real.sqrt (w.V k)) ∧
    (∀ (k : ℕ) (M : ℝ), 0 < w.P {ω | M < -σ * w.rhoL k ω})
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**Match.** The English matches Result. The cross-epoch cap (σρ_Λ(j) ≤ 10 ρ_M(k)√V(k) almost surely, for all j and k) and the unbounded opposite tail at every epoch are both stated correctly. The phrase "bounded by one constant for all of cosmic history" goes slightly beyond what Result says, but it is fair: the bound is really |α|, and the scaling assumption makes ρ_M√V constant within fixed factors.

**Why the result does not rest on the wild part.**
- **It is a property of any Poisson variable.** Clause (1) only says ρ_Λ = α·(N−V)/V, an affine function of a Poisson count. A count can't be negative, so (N−V)/V ≥ −1, which caps one sign at |α|. The Poisson distribution can take any value with positive probability, so the other tail is unbounded. Any affine function of any Poisson variable behaves this way. The physics claims (Λ is spacetime-atom noise, it tracks ρ_M, it changes sign) add nothing. Clause (3), the sign change, is never used at all.
- **Clause (2) only renames the constant.** It turns |α| into 10 ρ_M(k)√V(k). That is just substituting α² ≤ 100 ρ_M²V, so it adds no content.
- **The cap is physically empty.** Under FRW scaling, ρ_M ~ t⁻² and √V ~ t², so 10 ρ_M√V = O(1) in Planck units. The "hard cap" therefore says the dark energy is at most about 10 Planck densities on one side. That is roughly 120 orders of magnitude above the observed Λ and constrains nothing observable.
- **The asymmetry comes from this toy model, not from the papers.** Here Λ is set directly to (N−V)/V. In the papers, Λ ∝ (ΔN)/V with typical size ~ 1/√V and mean zero, and the stochastic models in Ahmed et al. and Everpresent Λ II use symmetric or Gaussian-like noise. The Lean hypothesis also leaves out the model's actual dynamics, such as dropping one Friedmann equation. So the asymmetry belongs to this formalization, not to what the hypothesis claims about the physics.

**Verdict:** not worth keeping. It is a trivial consequence of N ≥ 0 plus the Poisson distribution having no upper limit on N, and it has been dressed in physical units.

**Novelty.** One search: "causal set fluctuating cosmological constant asymmetric negative bound Poisson N ≥ 0 Ahmed Dodelson Greene Sorkin". It found the background papers (Everpresent Λ, Everpresent Λ II, and reviews) but nothing stating this particular one-sided bound, most likely because it is too trivial to publish.

Sources:
- [Everpresent Lambda, astro-ph/0209274](https://arxiv.org/abs/astro-ph/0209274)
- [ar5iv version](https://ar5iv.arxiv.org/html/astro-ph/0209274)
- [Everpresent Lambda II, arXiv:1210.2589](https://arxiv.org/pdf/1210.2589)
- [arXiv:0710.1675](https://www.arxiv.org/pdf/0710.1675)
- [Causal set approach review, arXiv:1903.11544](https://arxiv.org/pdf/1903.11544)
- [Out of Nowhere, arXiv:2009.02951](https://arxiv.org/pdf/2009.02951)
