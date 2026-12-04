# Fluctuating dark energy has a fixed floor on one side and no bound on the other

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [060-fluctuating-dark-energy-has-a-fixed-floor-on-one-side-and-no-try3.lean](060-fluctuating-dark-energy-has-a-fixed-floor-on-one-side-and-no-try3.lean)

## Result
Take any discretely sampled FRW history that carries a unit-density Poisson sprinkling and satisfies the everpresent-Λ hypothesis. Then there is a sign s = ±1 and a constant L > 0 such that:

1. **The floor is small compared with matter.** At every epoch k, L ≤ 10 ρ_M(k) √V(k).
2. **There is a floor.** Almost surely, at every epoch, s·ρ_Λ ≥ −L. In one direction the dark energy can never go past a single fixed value L, for all of cosmic time.
3. **There is no ceiling.** In the other direction it is unbounded. For every epoch k and every threshold M, the event s·ρ_Λ(k) > M has positive probability.

So the fluctuating dark energy is skewed. It is bounded on one side by a constant that is fixed over cosmic time and is at most 10 ρ_M √V at every epoch. On the other side it has unbounded excursions at every epoch.

## How it follows from the hypothesis
1. Unpack the hypothesis to get a coupling α ≠ 0, the a.s. identity ρ_Λ(k) = α (N_k − V_k)/V_k, and the comparability bound α²/V_k ≤ 100 ρ_M(k)².
2. Pick s = sign α, so that s·α = |α|, and set L = |α| > 0. Then a.s. s·ρ_Λ(k) = |α| (N_k − V_k)/V_k.
3. **Floor.** N_k ≥ 0 and V_k > 0, so (N_k − V_k)/V_k ≥ −1. Hence s·ρ_Λ(k) ≥ −|α| = −L almost surely.
4. **The floor is set by matter.** Clearing denominators in clause (2) gives α² ≤ 100 ρ_M² V = (10 ρ_M √V)². Taking square roots gives |α| ≤ 10 ρ_M(k) √V(k).
5. **No ceiling.** For a threshold M, choose an integer n > V_k + V_k |M|/|α|. Look at the cylinder of histories with no atoms in shells 0..k−1 and n atoms in shell k. On it N_k = n.
6. All shell volumes are positive because V grows. So the Poisson law gives this cylinder positive probability.
7. On the cylinder (up to a null set), |α|(n − V_k)/V_k > |M| ≥ M. Monotonicity of P on a.e. inclusions then gives P(s·ρ_Λ(k) > M) > 0.

## Why the hypothesis is needed
The floor and the missing ceiling both come from the wild claim that dark energy is a fixed multiple of the Poisson fluctuation of the number of atoms:
- The floor exists because an atom count cannot be negative.
- The missing ceiling comes from the unbounded Poisson tail, which the nonzero coupling carries over to ρ_Λ.
- The bound on L by ρ_M √V is the "always comparable to matter" clause.

Nothing in the bare World structure forces any of this. In the world `W0`, which has the same cosmology and the same sprinkling but a dark energy that is identically 0, the "no ceiling" part already fails at k = 0 with M = 0. That is the `needs` theorem.

```lean
open MeasureTheory

def Result (w : World) : Prop :=
  ∃ s L : ℝ, (s = 1 ∨ s = -1) ∧ 0 < L ∧
    (∀ k, L ≤ 10 * w.rhoM k * Real.sqrt (w.V k)) ∧
    (∀ k, ∀ᵐ ω ∂w.P, -L ≤ s * w.rhoL k ω) ∧
    (∀ (k : ℕ) (M : ℝ), 0 < w.P {ω | M < s * w.rhoL k ω})
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**1. MATCH: NO.** The formal clauses mostly agree with the English, but the prose misreads clause 1 in a way that matters for the physics.
- **Clause 1 is not "small compared with matter."** It gives L ≤ 10 ρ_M(k)√V(k). The World structure assumes ρ_M ~ t⁻² and V ~ t⁴, so ρ_M√V is roughly constant. The clause only says L is at most an O(1) number fixed by the scaling constants.
- **The floor ends up far larger than matter.** L is fixed over cosmic time while ρ_M → 0. So late on, the floor −L is enormously larger in magnitude than ρ_M. The prose implies the opposite of what holds asymptotically.
- **The floor sits far below the typical fluctuations.** The floor is at (N−V)/V = −1, while typical fluctuations are only of size 1/√V. Calling the dark energy "skewed" because of this is misleading. That is an empty-cosmos event, and the distribution is essentially symmetric at the scale where anything happens.
- **"Unbounded excursions at every epoch"** is just the infinite support of the Poisson law. It is not a physical statement about excursions.

**2. FROM_WILD: NO.** The result is "an affine image α(N−V)/V, with α ≠ 0, of a Poisson variable N is bounded below on one side and has unbounded support on the other." That is elementary probability: N ≥ 0, and the Poisson law gives positive mass to every n.
- **The hypothesis only supplies a formula.** Its "dark energy is Poisson noise" part is used just to substitute a formula for ρ_Λ.
- **The sign-change clause (3) is never used.** That clause is the most characteristic "changes sign" content.
- **The comparability clause is used only by squaring the bound.** Rearranging α²/V ≤ 100ρ_M² gives |α| ≤ 10ρ_M√V, nothing more.
- **The `needs` witness W0 is trivial.** It sets ρ_Λ ≡ 0, so it only shows that a constant has no unbounded tail.
- **The model's own literature undercuts the floor.** ADGS-style models are about fluctuations of order ±1/√V (ΔN ~ √N). A floor at the absolute bound −1 (an empty past light cone) has no cosmological role.

**3. NOVELTY: KNOWN.** I ran one standard web search ("everpresent Lambda causal set dark energy fluctuation skewed bounded below Poisson N - V"). It found no paper presenting a "floor / no ceiling" result for everpresent Λ. The lack of a paper reflects how trivial the statement is: (N−V)/V ≥ −1 and the unbounded Poisson tail are textbook facts. The literature already analyses this model more carefully: there are stochastic Λ-history models, Zuntz's light-cone power spectrum, and the "never-present Λ" constraint.

Verdict: not worth keeping. It is a trivial Poisson-support fact presented as physics, and the English summary inverts its meaning at late times.

Sources:
- [Ahmed, Dodelson, Greene, Sorkin, Everpresent Λ (astro-ph/0209274)](https://arxiv.org/abs/astro-ph/0209274)
- [Everpresent Λ, ar5iv version](https://ar5iv.arxiv.org/html/astro-ph/0209274)
- [Everpresent Lambda II: Structural Stability (1210.2589)](https://arxiv.org/pdf/1210.2589)
- [A Strong Constraint on Ever-Present Lambda (gr-qc/0612128)](https://arxiv.org/pdf/gr-qc/0612128)
- [The CMB in a Causal Set Universe (0711.2904)](https://arxiv.org/pdf/0711.2904)
- [Stochastic everpresent Λ model, 2017 (1703.06265)](https://ar5iv.arxiv.org/html/1703.06265)
- [The causal set approach to quantum gravity (1903.11544)](https://arxiv.org/pdf/1903.11544)
