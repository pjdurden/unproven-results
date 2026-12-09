# Everpresent Lambda: at every epoch there is a positive chance that dark energy exceeds the ambient density by a factor of √V/10

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [060-everpresent-lambda-at-every-epoch-there-is-a-positive-chance-try1.lean](060-everpresent-lambda-at-every-epoch-there-is-a-positive-chance-try1.lean)

## Result
Take any epoch k. With positive probability, the dark-energy density satisfies

  V_k · ρ_M,k² ≤ 100 · ρ_Λ,k²,  that is, |ρ_Λ,k| ≥ (√V_k / 10) · ρ_M,k.

V_k is the 4-volume of the causal past in Planck units, which is about 10^240 today. So the model gives a nonzero chance, at every epoch, of a dark-energy density about 10^119 times the matter density. Typical histories still have dark energy comparable to the ambient density. Rare histories have a catastrophically large one, and the model cannot exclude them.

## How it follows from the hypothesis
1. Each shell volume `dV V i` is positive, because V is positive and strictly increasing.
2. By the Poisson law, the cylinder event "every shell up to epoch k is empty" has probability ∏ e^{-dV_i} > 0.
3. On that event the causal past holds no atoms, so `cnt k ω = 0`.
4. Clause (1) of the hypothesis holds almost surely, so its failure set is null. Outside that null set, on the empty-past event, ρ_Λ,k = α·(0 − V)/V = −α. So ρ_Λ,k² = α² on a set of positive measure.
5. Clause (2) gives ρ_M² / 100 ≤ α² / V. Multiplying by V > 0 gives V·ρ_M² ≤ 100·α² = 100·ρ_Λ,k² on that set.
6. Monotonicity plus a union bound with the null set: P(empty past) ≤ P(target) + 0. So the target event has positive probability.

## Why the hypothesis is needed
In the world `W0` the dark energy is identically 0 while V and ρ_M are positive. The target event then requires V·ρ_M² ≤ 0, so it is empty and has probability 0. The result only appears when two things hold together: the dark energy is tied to the atom count with a fixed coupling, and that coupling is fixed at the scale √V·ρ_M (clause 2).

```lean
/-- At every epoch, with positive probability, the dark energy exceeds the ambient
density by at least the factor `√V / 10` (stated without square roots). -/
def Result (w : World) : Prop :=
  ∀ k : ℕ, 0 < w.P {ω | w.V k * w.rhoM k ^ 2 ≤ 100 * w.rhoL k ω ^ 2}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** The headline statement and the "|ρ_Λ,k| ≥ (√V_k/10)·ρ_M,k" line say exactly what `Result` says: for every k, P{V_k·ρ_M,k² ≤ 100·ρ_Λ,k²} > 0. The surrounding commentary goes further than `Result`. It says typical histories have dark energy comparable to the ambient density, and it calls rare histories "catastrophic" with a magnitude of about 10^119. `Result` doesn't state either of these, so treat them as commentary, not as part of the claim. The core claim matches.
- **The proof only uses the hypothesis trivially.** Two facts carry it:
  - A Poisson count has full support, so the empty causal past (N = 0) has probability e^{-V} > 0. That is elementary probability.
  - Clause (1) is the model's definition, ρ_Λ = α(N − V)/V. At N = 0 this gives ρ_Λ = −α.

  Clause (2) only sets the scale: it forces α² to be about V·ρ_M². So |ρ_Λ| = |α| ≈ √V·ρ_M follows by definition. The "big" factor √V/10 is just clause (2) read back at the extreme point N = 0. Clause (3), the sign changes, is never used. Nothing here depends on dark energy actually being Poisson noise of spacetime atoms. The result follows from the clauses as written plus the fact that Poisson variables have full support. It is essentially a special case of the hypothesis.
- **The physics is empty.** The event has probability about e^{-10^240}, so it constrains nothing and is not observable. The magnitude also comes from how the hypothesis was formalised: an O(1) relative deviation, (N − V)/V = −1, multiplied by a coupling of order √V·ρ_M. In Sorkin's actual model, Λ ~ (N − V)/V sits at the natural ~1/√V fluctuation scale. The "catastrophe" is just the fact that a deviation of order 1 is allowed. Most of the hypothesis's content doesn't touch the result, and the hypothesis isn't needed in a non-trivial way.
- **Searches.** I ran one search for Everpresent Λ together with Poisson tail, large deviation and empty causal past. It found nothing that states this tail bound explicitly. Related known work:
  - The original Everpresent Λ paper: https://arxiv.org/abs/astro-ph/0209274
  - Barrow (2006), "A Strong Constraint on Ever-Present Lambda": https://arxiv.org/pdf/gr-qc/0612128. My search summary says it argues the model has problems with large fluctuations, especially negative ones; I didn't check the paper itself.
  - Cosmological tests of Everpresent Λ: https://arxiv.org/pdf/1703.06265
  - Fluctuations and correlations in causal set theory: https://arxiv.org/pdf/2407.03395

  The statement itself is trivial enough that nobody would publish it. Recommendation: discard.
