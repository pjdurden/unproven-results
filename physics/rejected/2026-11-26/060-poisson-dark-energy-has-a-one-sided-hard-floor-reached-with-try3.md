# Poisson dark energy has a one-sided hard floor, reached with probability exactly e^{-V}

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-11-26
- Status: REJECTED
- Lean: [060-poisson-dark-energy-has-a-one-sided-hard-floor-reached-with-try3.lean](060-poisson-dark-energy-has-a-one-sided-hard-floor-reached-with-try3.lean)

## Result

Any World that satisfies the hypothesis has a fixed nonzero value L, the same at every epoch, with two properties:

1. **One-sided floor.** Almost surely, at every epoch, ρ_Λ/L ≤ 1. On L's side of zero, dark energy can never go past L. On the other side it has no bound.
2. **Exact void probability.** At epoch k, the probability that the dark energy sits exactly on the floor is P{ρ_Λ(k) = L} = e^{-V(k)}, where V(k) is the 4-volume of the causal past.

In physical terms, dark energy here is a skewed variable. One sign is capped at the value an empty causal past would give. The cap is reached only when the whole causal past contains no spacetime atoms, and that happens with probability exactly e^{-V}. The other sign has no cap.

## How it follows from the hypothesis

1. Take α from the hypothesis and set L = −α ≠ 0.
2. **Algebra (`key`).** α((N−V)/V) = α(N/V) − α.
3. **Floor (`floor_le`).** Atom counts are natural numbers, so N ≥ 0 and N/V ≥ 0. Then α((N−V)/V)/(−α) = 1 − N/V ≤ 1. Clause (1) holds almost surely, so ρ_Λ(k)/L ≤ 1 almost surely.
4. **Reaching the floor means an empty past (`eq_floor_iff`, `cnt_zero_iff`).** Since α ≠ 0 and V > 0, α((N−V)/V) = −α holds exactly when N = 0. N is a sum of shell counts in ℕ, so N = 0 exactly when every shell i ≤ k is empty.
5. **Event identification.** By clause (1), the event {ρ_Λ(k) = L} equals the cylinder event {ω i = 0 for all i ≤ k}, up to a null set.
6. **Poisson law (`prod_void`).** The `law` field gives that cylinder probability as ∏_{i≤k} poisL(dV_i, 0) = ∏ e^{-dV_i} = e^{-∑ dV_i}.
7. **Telescoping (`sum_dV`).** The shell volumes add up to the volume of the whole past: ∑_{i≤k} dV_i = V(k). So the probability is e^{-V(k)}.

## Why the hypothesis is needed

In the World W0, the dark energy is identically 0. W0 meets every structural condition, including the Poisson sprinkling law. But for any L ≠ 0 the event {ρ_Λ = L} is empty, so its probability is 0, while e^{-V(0)} > 0. The result therefore fails in W0.

Two parts of the hypothesis do the work:
- The floor exists because dark energy is the counting noise of discrete atoms (N ∈ ℕ).
- The exact value e^{-V} comes from the Poisson law of the sprinkling together with the nesting of the causal pasts, which is what makes the shell volumes telescope.

```lean
open MeasureTheory

/-- There is a fixed nonzero "empty-past" value `L` of the dark energy: almost surely
`ρ_Λ / L ≤ 1` at every epoch (a one-sided hard floor), and at epoch `k` the dark energy
equals `L` with probability exactly `e^{-V k}`. -/
def Result (w : World) : Prop :=
  ∃ L : ℝ, L ≠ 0 ∧ ∀ k : ℕ,
    (∀ᵐ ω ∂w.P, w.rhoL k ω / L ≤ 1) ∧
    w.P {ω | w.rhoL k ω = L} = ENNReal.ofReal (Real.exp (-w.V k))
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Why MATCH is NO.** The English says more than Result does. Result only states that an L ≠ 0 exists with (a) almost surely ρ_Λ(k)/L ≤ 1 and (b) P{ρ_Λ(k) = L} = e^{-V(k)}. The English also says "on the other side it has no bound" and "the cap is reached only when the whole causal past contains no spacetime atoms." Neither of these is in Result. The no-upper-bound claim is not formalised at all. The "only when empty" claim is used in the proof but is not stated in Result. The physics framing ("dark energy is a skewed variable") is also editorial.
- **Why FROM_WILD is NO.** Only clause (1) of the Hypothesis is used: ρ_Λ = α(N − V)/V almost surely. Clause (2), comparability to ρ_M, and clause (3), sign changes, play no part. The wild content is "dark energy is Poisson noise that tracks the ambient density." Neither of those parts is used. What remains is:
  - The floor is the trivial fact that N ∈ ℕ, so (N − V)/V ≥ −1. Any normalised count fluctuation has this lower bound.
  - The probability e^{-V} is the textbook Poisson void probability. It comes straight from the `law` field, which is a modelling assumption that every World carries, plus telescoping of the shell volumes.
  - The W0 counterexample only shows that you need *some* link between ρ_Λ and N. It does not show that Sorkin's physics is needed. Result is the Poisson void probability rewritten through a linear ansatz.
- **Why NOVELTY is KNOWN.** The causal-set literature states e^{-V} as the probability that a region of volume V contains no sprinkled elements. One source in the search gives it directly. Others in the results use the same e^{-V} void probability to bound the chance of nuclear-sized voids. The floor ρ_Λ ≥ −α also falls out of the ADGS ansatz immediately. One causal-set search was run ("Poisson point process void probability exp(-V) causal set sprinkling empty region").
- **Physically**, the result says the dark energy is fixed at −α only when the past contains no atoms. For a cosmological past, V is about 10^240 in Planck units, so this probability is effectively zero and the result predicts nothing observable. I don't think it is worth keeping.

Sources:
- [Fluctuations and Correlations in Causal Set Theory (arXiv:2407.03395)](https://arxiv.org/pdf/2407.03395)
- [Quantum Gravity Phenomenology, Lorentz Invariance and Discreteness (gr-qc/0311055)](https://arxiv.org/pdf/gr-qc/0311055)
- [Causal Set Phenomenology (arXiv:1009.1593)](https://arxiv.org/pdf/1009.1593)
- [The causal set approach to quantum gravity (arXiv:1903.11544)](https://arxiv.org/pdf/1903.11544)
- [Discreteness and the transmission of light from distant sources (arXiv:1009.3058)](https://arxiv.org/pdf/1009.3058)
- [Ahmed, Dodelson, Greene, Sorkin (astro-ph/0209274)](https://arxiv.org/abs/astro-ph/0209274)
