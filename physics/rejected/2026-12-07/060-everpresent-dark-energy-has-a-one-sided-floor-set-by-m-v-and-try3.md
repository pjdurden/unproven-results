# Everpresent dark energy has a one-sided floor set by ρ_M√V and an atom-count ratchet

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [060-everpresent-dark-energy-has-a-one-sided-floor-set-by-m-v-and-try3.lean](060-everpresent-dark-energy-has-a-one-sided-floor-set-by-m-v-and-try3.lean)

## Result
Take any world that satisfies the hypothesis. There is a fixed sign σ ∈ {+1, −1} and a fixed positive constant β with two properties.

- **Scale of β.** At every epoch, β² is within a factor 100 of ρ_M²·V. Under the FRW scaling ρ_M ~ t⁻² and V ~ t⁴, constants that do not depend on cosmic time bound β above and below.
- **Floor and ratchet.** Almost surely, at every epoch k:
  - **Floor:** σρ_Λ(k) ≥ −β. The dark energy has a hard floor on one side and can never go more than β past it, however long one waits. The other side has no bound.
  - **Ratchet:** V_k(σρ_Λ(k) + β) ≤ V_{k+1}(σρ_Λ(k+1) + β). Along a history, the volume-weighted shifted dark energy never decreases. So from one epoch to the next, the dark energy can fall toward the floor only by a limited amount: σρ_Λ(k+1) ≥ (V_k/V_{k+1})(σρ_Λ(k) + β) − β. It can rise by any amount.

So the fluctuations are random but not symmetric. They have a floor on one side and a bounded fall per epoch toward it. Two facts cause this: atoms cannot be removed, and the causal past of a later epoch contains every atom of an earlier one.

## How it follows from the hypothesis
1. Part (1) of the hypothesis gives one coupling α ≠ 0 such that, almost surely, ρ_Λ(k) = α(N_k − V_k)/V_k, where N_k = `cnt k ω`.
2. Part (2) says α²/V is within a factor 100 of ρ_M². Multiplying through by V > 0 gives ρ_M²V ≤ 100α² and α² ≤ 100ρ_M²V.
3. Set σ = sign(α) and β = σα = |α| > 0. Then β² = α², so step 2 gives the stated scale of β.
4. The lemma `aux` is plain algebra: V(α(N−V)/V + α) = αN. Multiplying by σ shows that, on the almost-sure set from step 1, V_k(σρ_Λ(k) + β) = |α|·N_k.
5. Since N_k ≥ 0 and V_k > 0, σρ_Λ(k) + β ≥ 0. This is the floor.
6. The pasts are nested, so N_{k+1} = N_k + ω(k+1) ≥ N_k (`cnt_succ`). Multiplying by |α| > 0 and using step 4 at epochs k and k+1 gives the ratchet.
7. `filter_upwards` combines the two almost-sure identities at k and k+1. Steps 4 to 6 are the lemma `core`; steps 2 and 3 are in `main`.

## Why the hypothesis is needed
The Poisson world by itself forces none of this, because without the hypothesis ρ_Λ is unrestricted. Take the same Poisson world (V = t⁴, ρ_M = t⁻², so ρ_M²V = 1). Set ρ_Λ = −100 at epoch 0 and +100 at every later epoch.

- Any allowed β satisfies β² ≤ 100, so β ≤ 10.
- σ = +1 breaks the floor at epoch 0, since −100 + β < 0.
- σ = −1 breaks the floor at epoch 1, since −100 + β < 0.

These failures happen in every history, and the whole space has positive probability, so the almost-sure statement fails. The hypothesis is what makes ρ_Λ an affine function of the atom count, with a coupling fixed by the ambient density.

```lean
open MeasureTheory

/-- One-sided floor and ratchet for the dark energy: there is a fixed sign `σ` and a fixed
scale `β > 0`, with `β ^ 2` within a factor 100 of `rhoM ^ 2 * V` at every epoch, such that
almost surely, at every epoch, `σ * rhoL ≥ -β`, and `V * (σ * rhoL + β)` never decreases
from one epoch to the next. -/
def Result (w : World) : Prop :=
  ∃ σ β : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < β ∧
    (∀ k, w.rhoM k ^ 2 * w.V k ≤ 100 * β ^ 2 ∧ β ^ 2 ≤ 100 * w.rhoM k ^ 2 * w.V k) ∧
    ∀ k, ∀ᵐ ω ∂w.P, 0 ≤ σ * w.rhoL k ω + β ∧
      w.V k * (σ * w.rhoL k ω + β) ≤ w.V (k + 1) * (σ * w.rhoL (k + 1) ω + β)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English goes beyond what Result says in a few places:
  - It says "The other side has no bound" and that the dark energy "can rise by any amount". Result proves no unboundedness. It only gives a lower floor and monotonicity, so these are extra claims that were never formalised.
  - It says the asymmetry comes from "atoms cannot be removed" and nested pasts. That is true as an explanation, but it is commentary, not content of Result.
  - It presents the result as physically meaningful. Result alone is weaker and empty, as explained below.
- **FROM_WILD.** Once part (1) is assumed, the result is just two facts about counting:
  - The ratchet: V_k(σρ_Λ + β) = |α|·N_k, and N_k only grows because nested pasts share their atoms (`cnt_succ`).
  - The floor: N_k ≥ 0 gives (N−V)/V ≥ −1.
  - Neither fact depends on the wild claim that dark energy is Poisson noise. Both come from the modelling assumptions: counts are non-negative and the pasts nest.
  - Part (2) is used only to rename |α| as β and to restate its scale. Part (3), the sign changes and the actual "fluctuating" content, is never used.
  - So any affine function of a nested non-negative count satisfies Result. Its one link to the hypothesis is that the hypothesis makes ρ_Λ such a function.
- **The result is physically empty.**
  - Under FRW scaling, β ~ ρ_M√V ~ t⁻²·t² = O(1) in Planck units. The "floor" is therefore around Planck density.
  - The typical fluctuation is β/√V, which is about √V times smaller than the floor. In the present universe √V ~ 10¹²⁰.
  - Reaching the floor requires N = 0, an empty causal past, which has probability e^{−V}.
  - The ratchet says (N−V)/V can drop by at most a fraction V_k/V_{k+1} per step. That is also just "you can't lose atoms".
  - None of this is testable, and it does nothing about the coincidence problem.
- **Fidelity of the model.** In Sorkin and ADGS, Λ ~ δV/V² comes from fluctuations of the conjugate 4-volume in unimodular gravity, modelled as a stochastic process. It is not literally fixed-α × (N−V)/V of the exact atom count. So the floor and ratchet are artifacts of this particular formalisation.
- **NOVELTY.** One search: "everpresent Lambda causal set dark energy lower bound one-sided fluctuation". It found no paper that states this exact bound. I'm still marking it KNOWN because the bound is immediate from Poisson counts: N ≥ 0 gives (N−V)/V ≥ −1. The literature also already discusses the sign asymmetry and positivity of the fluctuations, for example gr-qc/0612128 below.
- **Verdict:** not worth keeping.

Sources:
- [Everpresent Lambda (astro-ph/0209274)](https://arxiv.org/abs/astro-ph/0209274)
- [Everpresent Lambda PDF](https://arxiv.org/pdf/astro-ph/0209274)
- [A Strong Constraint on Ever-Present Lambda (gr-qc/0612128)](https://arxiv.org/pdf/gr-qc/0612128)
- [Sorkin, 0710.1675](https://www.arxiv.org/pdf/0710.1675)
- [The causal set approach to quantum gravity (1903.11544)](https://arxiv.org/pdf/1903.11544)
- [The CMB in a Causal Set Universe (0711.2904)](https://arxiv.org/pdf/0711.2904)
