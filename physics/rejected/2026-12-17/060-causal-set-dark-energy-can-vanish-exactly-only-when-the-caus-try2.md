# Causal-set dark energy can vanish exactly only when the causal past has a whole number of Planck volumes

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [060-causal-set-dark-energy-can-vanish-exactly-only-when-the-caus-try2.lean](060-causal-set-dark-energy-can-vanish-exactly-only-when-the-caus-try2.lean)

## Result

At every epoch k, the dark-energy density is exactly zero with positive probability if and only if the 4-volume V_k of the causal past is a whole number (in Planck units):

P(ρ_Λ(k) = 0) > 0  ⟺  V_k ∈ ℕ.

If the past volume is not a whole number, exact cancellation happens with probability zero. If it is a whole number, cancellation happens with probability strictly greater than zero. So whether the vacuum energy can switch off exactly at a given epoch depends on a number-theoretic property of the past 4-volume. This is a signature of spacetime being made of discrete atoms. A density with a continuous distribution would vanish with probability zero at every epoch.

## How it follows from the hypothesis

1. Clause (1) of the hypothesis gives a coupling α ≠ 0. For almost every history, ρ_Λ(k) = α (N_k − V_k)/V_k, where N_k = `cnt k ω` is the number of atoms in the causal past. So the set of histories where this formula fails has measure zero (`hnull`).
2. (⇒) Suppose V_k is not a whole number. Take a history where ρ_Λ(k) = 0 and the formula holds. Since α ≠ 0 and V_k > 0, it follows that N_k − V_k = 0, so V_k = N_k ∈ ℕ. That is a contradiction. So the set {ρ_Λ(k) = 0} lies inside the null set from step 1, and its probability is 0.
3. (⇐) Suppose V_k = n with n ∈ ℕ. Take the cylinder of histories that put n atoms into shell k and none into the earlier shells. Every shell volume is positive: dV_0 = V_0 > 0 and dV_{i+1} = V_{i+1} − V_i > 0, because the pasts grow. So the Poisson law `law` gives this cylinder probability ∏ poisL(dV_i, s_i) > 0 (`cylW_pos`).
4. On that cylinder N_k = n (`cnt_of_zero`). So wherever the formula of step 1 holds, ρ_Λ(k) = α (n − n)/n = 0. The cylinder therefore lies inside {ρ_Λ(k) = 0} together with the null set. Subadditivity gives 0 < P(cylinder) ≤ P(ρ_Λ(k) = 0) + 0.

## Why the hypothesis is needed

The setting allows any random dark-energy field. In the world W2, the sprinkling and the FRW background are the same as in the example worlds, but ρ_Λ ≡ 1. There V_0 = 16 is a whole number, yet ρ_Λ(0) = 0 has probability zero, so the Result fails. The equivalence holds only when dark energy is a nonzero multiple of the atom-count fluctuation (N − V)/V. That is the claim that Λ is Poisson noise of spacetime atoms. Step 2 also needs the coupling α ≠ 0.

```lean
open MeasureTheory

/-- At every epoch, exact vanishing of the dark energy has positive probability
iff the causal-past 4-volume is a whole number of Planck volumes. -/
def Result (w : World) : Prop :=
  ∀ k : ℕ, (0 < w.P {ω | w.rhoL k ω = 0} ↔ ∃ n : ℕ, w.V k = (n : ℝ))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH.** The headline and the boxed statement, P(ρ_Λ(k)=0) > 0 ⟺ V_k ∈ ℕ, are exactly what `Result` says. Two extra sentences in the English go beyond it and should be cut: "a signature of spacetime being made of discrete atoms" and "a continuous distribution would vanish with probability zero". They are commentary, not part of the formal statement, so I still count this as a match.
- **FROM_WILD: NO.**
  - Only clause (1) of the hypothesis and α ≠ 0 are used. The physically substantive parts are never used: clause (2), that dark energy is comparable to the ambient density, and clause (3), that it changes sign.
  - Once ρ_Λ = α(N−V)/V almost surely, the Result reduces to a basic fact about N, the count of atoms in the causal past. N is a Poisson variable on the integers with mean V > 0, so P(N = V) > 0 exactly when V is an integer. That is elementary probability, and the modelling assumption `law` already supplies it. The hypothesis only fixes ρ_Λ as a function of N; any injective function of N would give the same kind of theorem.
  - The physics is not meaningful. Whether V is a "whole number" depends on choosing the discreteness volume to be exactly 1 in Planck units. That is a convention, and changing the unit or the sprinkling density changes which epochs count as "integer".
  - In Ahmed–Dodelson–Greene–Sorkin, Λ ~ ±1/√V is a statement about the size of the fluctuation (from ΔΛ·ΔV ~ 1). It is not an exact pointwise identity ρ_Λ = α(N−V)/V. The exact identity is an artifact of the Lean formalisation, so "Λ vanishes exactly" is not a prediction of the physical theory.
  - Neither direction is observable.
- **NOVELTY.** One web search found the Everpresent-Λ framework and work on Poisson fluctuations in causal sets, but nothing stating this integer-volume criterion. Not finding it here is expected because the result is trivial, not because it is new.
- **Verdict: not worth keeping.** It is a trivial lattice-support property of the Poisson distribution, presented as physics.

Sources:
- [Everpresent Lambda (astro-ph/0209274)](https://arxiv.org/pdf/astro-ph/0209274)
- [Fluctuations and Correlations in Causal Set Theory (2407.03395)](https://arxiv.org/pdf/2407.03395)
- [Everpresent Lambda II (1210.2589)](https://ar5iv.arxiv.org/html/1210.2589)
- [Quantum Foam, Gravitational Thermodynamics, and the Dark Sector (1701.00017)](https://arxiv.org/pdf/1701.00017)
