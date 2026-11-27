# Fluctuating dark energy has a one-sided floor set by matter density times the square root of the causal-past volume

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-11-26
- Status: REJECTED
- Lean: [060-fluctuating-dark-energy-has-a-one-sided-floor-set-by-matter-try1.lean](060-fluctuating-dark-energy-has-a-one-sided-floor-set-by-matter-try1.lean)

## Result
Take any world that satisfies the hypothesis. Then there is one sign σ = ±1 such that at every epoch k, almost surely,

σ · ρ_Λ(k) ≥ −10 · ρ_M(k) · √V(k).

The sign σ is the sign of the coupling, so it is the same at every epoch and in every history of that world. In that one direction, the dark energy can never go further than about ρ_M√V, which is ten times the matter density times the square root of the causal-past 4-volume. The other direction has no such limit.

The floor comes from a simple fact: you cannot count fewer than zero spacetime atoms. The comparability clause fixes the size of the coupling at about ρ_M√V, and that turns the one-sided limit on the atom count into a one-sided limit on the dark energy. So fluctuating dark energy has a definite, testable asymmetry: large swings in one fixed direction are ruled out.

## How it follows from the hypothesis
1. The hypothesis gives one coupling α. Almost surely, ρ_Λ(k) = α·q_k, where q_k = (N_k − V_k)/V_k and N_k is the number of atoms in the causal past.
2. N_k is a natural number, so N_k ≥ 0. Since V_k > 0, this gives q_k ≥ −1 for every history (lemma `hq`).
3. The upper half of the comparability clause says α²/V_k ≤ 100 ρ_M(k)². Multiply through by V_k and use (√V_k)² = V_k to get α² ≤ (10 ρ_M(k) √V_k)². The right-hand side is nonnegative, so |α| ≤ 10 ρ_M(k) √V_k (lemma `alpha_bound`).
4. Let σ be the sign of α. If α ≥ 0, step 2 gives α·q_k ≥ −α = −|α|. If α < 0, it gives −α·q_k ≥ α = −|α|. Either way, σ·ρ_Λ(k) ≥ −|α| ≥ −10 ρ_M(k) √V_k almost surely, by step 3. Since α does not depend on k, neither does σ.

## Why the hypothesis is needed
On its own, the World structure puts no limit on ρ_Λ. The counterexample `W2` keeps every other field of the model world, including the same Poisson law and FRW scaling, and sets:

ρ_Λ(k) = −(10 ρ_M √V + 1) on histories with no atom in the first shell, and +(10 ρ_M √V + 1) otherwise.

Both kinds of history have positive probability, because they are cylinder sets of the Poisson law. With σ = 1 the bound fails on the first set, and with σ = −1 it fails on the second. So the bound depends on two specific parts of the hypothesis: dark energy is proportional to the atom-count fluctuation, and the coupling has the size the comparability clause requires.

```lean
open MeasureTheory

/-- One-sided floor: in a fixed direction `σ` (the same at all epochs), the dark energy never
falls below `-10 ρ_M √V`. -/
def Result (w : World) : Prop :=
  ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
    ∀ k, ∀ᵐ ω ∂w.P, -(10 * w.rhoM k * Real.sqrt (w.V k)) ≤ σ * w.rhoL k ω
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH is NO, because the English says more than Result does.** Result only says that some σ = ±1 exists with σ·ρ_Λ(k) ≥ −10 ρ_M(k)√V(k) almost surely. The English adds three things Result does not contain:
  - σ is the sign of the coupling.
  - "The other direction has no such limit." Result does not state or prove this.
  - Fluctuating dark energy has "a definite, testable asymmetry: large swings in one fixed direction are ruled out."
- **The "testable asymmetry" claim is physically empty.** The comparability clause makes the r.m.s. of ρ_Λ equal to |α|/√V, which is about ρ_M. The floor is −|α|, which is about ρ_M·√V. In Planck units √V ~ t² ~ 10^120 today, so the floor sits roughly 10^120 standard deviations below the typical value. It rules out nothing a measurement could see. Calling it a "large swing ruled out" is misleading.
- **FROM_WILD is NO.** The bound is just the fact that a count is non-negative (N ≥ 0, so (N−V)/V ≥ −1). The Poisson/natural-number counting comes from the modelling setup in World, not from the wild claim. The hypothesis contributes only "ρ_Λ = α·q" plus the size of α from the comparability clause. The wild content is that dark energy is this noise, that it tracks the ambient density, and that it changes sign. The sign-change clause (3), the most distinctive part, is never used. The result restates "a Poisson relative fluctuation is ≥ −1", scaled by α. The counterexample W2 only shows that a ρ_Λ with no constraints has no floor, which is trivial.
- **Novelty.** I ran one search (Sorkin, everpresent Λ, Poisson N−V, bounded below, asymmetry). It turned up no paper that states this one-sided floor, so I've marked it NOT FOUND. That is because it is too trivial to publish, not because it is new. The literature models ΔΛ ~ 1/√V as a symmetric ± fluctuation (e.g. S = Σ ±ħ). That a Poisson count is non-negative is textbook and the papers don't remark on it. Pages seen: https://arxiv.org/pdf/0710.1675, https://arxiv.org/pdf/hep-th/0603057, https://arxiv.org/pdf/1210.2589, https://arxiv.org/pdf/2304.03819, https://arxiv.org/pdf/1903.11544, https://arxiv.org/pdf/0706.0041, https://arxiv.org/pdf/hep-th/9911102
- **Verdict: not worth keeping.** It is a trivial corollary of the modelling assumptions, and the English overstates it physically.
