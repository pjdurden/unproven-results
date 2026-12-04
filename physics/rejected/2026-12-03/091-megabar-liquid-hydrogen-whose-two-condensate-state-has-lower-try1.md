# Megabar liquid hydrogen whose two-condensate state has lower free energy than every state with at most one condensate

- Hypothesis: #91 Metallic hydrogen is a superconducting superfluid ([file](../../hypotheses/091-metallic-hydrogen-is-a-superconducting-superfluid.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [091-megabar-liquid-hydrogen-whose-two-condensate-state-has-lower-try1.lean](091-megabar-liquid-hydrogen-whose-two-condensate-state-has-lower-try1.lean)

## Result
Take the hydrogen model's total homogeneous free energy at pressure P and temperature T, with electron superfluid density ρe and proton superfluid density ρp:

F(ρe, ρp) = f_e(ρe) + f_p(ρp).

If the hypothesis holds, there is a metallic liquid state at P ≥ 1 Mbar and T > 0 with densities ρe > 0 and ρp > 0 whose free energy F(ρe, ρp) is strictly lower than F(σ, 0) and F(0, σ) for every σ ≥ 0. So the state where electrons and protons are both condensed beats the normal state. It also beats every state where only the electrons are superconducting and every state where only the protons are superfluid, at any density. The converse is also proved, so the two statements are equivalent.

## How it follows from the hypothesis
1. (`neg_of_cond`) If β > 0 and a species is condensed, then α < 0. If instead α ≥ 0, then f(σ) = ασ + (β/2)σ² ≥ 0 = f(0) for every σ ≥ 0, so ρ = 0 would be a minimiser. That contradicts condensation.
2. (`min_lemma`) If βρ = −α, then f(σ) − f(ρ) = (β/2)(σ − ρ)² ≥ 0. So ρ is a global minimiser of f.
3. (`neg_lemma`) For the same ρ with ρ > 0, f(ρ) = −(β/2)ρ² < 0. The condensed minimum lies strictly below the normal state.
4. (`key`) When α < 0, the point ρ = −α/β is positive and satisfies βρ = −α. Steps 2 and 3 then apply to it.
5. (`main`) The hypothesis gives a megabar metallic liquid state where both species are condensed. Steps 1 and 4 give each species a positive equilibrium density ρe, ρp. For any σ ≥ 0:
   - F(ρe, ρp) = f_e(ρe) + f_p(ρp) < f_e(σ) + 0 = F(σ, 0), because f_e(ρe) ≤ f_e(σ) and f_p(ρp) < 0 = f_p(0).
   - The bound F(ρe, ρp) < F(0, σ) follows the same way with the roles of the species swapped.
6. (`reverse`) Suppose some ρe, ρp > 0 beat every state with at most one condensate. Comparing against F(0, ρp) gives f_e(ρe) < f_e(0), so the electrons are condensed. Comparing against F(ρe, 0) gives the same for the protons.

## Why the hypothesis is needed
If the condensate exists in a world, the Result asks that world's state to be a megabar metallic liquid. The Result also needs both species to gain energy by condensing at the same time, and by step 6 that is exactly the hypothesis's double-condensation claim. In a world where dense hydrogen is never liquid, the Result fails, even if both condensates are favourable there (`needs`).

```lean
/-- Total homogeneous free energy of the electron and proton condensates. -/
def twoFluidFree (w : World) (P T ρe ρp : ℝ) : ℝ :=
  glFree (w.αe P T) (w.βe P T) ρe + glFree (w.αp P T) (w.βp P T) ρp

def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    ∃ ρe ρp : ℝ, 0 < ρe ∧ 0 < ρp ∧
      ∀ σ : ℝ, 0 ≤ σ →
        twoFluidFree w P T ρe ρp < twoFluidFree w P T σ 0 ∧
        twoFluidFree w P T ρe ρp < twoFluidFree w P T 0 σ
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **The verdict is to discard this.** The Result is the hypothesis reworded through the textbook Ginzburg–Landau (GL) minimisation, so it adds nothing.

**Match.** The English claims what Result says and no more. Result says there is a megabar metallic liquid state with ρe > 0 and ρp > 0 whose free energy F(ρe, ρp) is strictly below F(σ, 0) and F(0, σ) for every σ ≥ 0. Taking σ = 0 covers the "beats the normal state" line. The sentence "the converse is also proved" describes extra proofs, not the Result itself, so it adds no claim.

**From wild.** All the physics in the Result is copied straight from the hypothesis.
- The parts "P ≥ 1e11, T > 0, isLiquid, isMetal" are the same clauses as in the hypothesis, and isLiquid and isMetal are empty predicates.
- The free energy is f(ρ) = αρ + (β/2)ρ². For this f, being condensed (ρ = 0 is not a minimiser) is equivalent to α < 0, which is equivalent to having a minimiser at ρ = −α/β > 0 with f below zero. That is the standard GL result for one species.
- The model makes the free energy separable by construction: F(ρe, ρp) = f_e(ρe) + f_p(ρp). With that, "the two-condensate state beats every state with at most one condensate" is just "each species is condensed" stated twice. The proof's own `reverse` step confirms that Result and the hypothesis are logically equivalent.

So the Result restates the hypothesis using known mathematics plus a modelling assumption. It is not a consequence of anything specific to metallic hydrogen. The physically interesting content of Babaev, Sudbø and Ashcroft lies elsewhere and none of it appears here: the gauge-field coupling, the hierarchy of vortices and their very different stiffnesses (from the electron and proton masses), and the phase transition from superconductor to metallic superfluid in a magnetic field. The masses me and mp are never used.

**Novelty.** A two-component GL model with separate potentials for each species is the standard setup in the original paper and its follow-ups. That the minimum of αρ + (β/2)ρ² sits at −α/β with energy −α²/(2β) is textbook GL theory.

**Search run:** "Babaev Sudbo Ashcroft two-component Ginzburg-Landau metallic hydrogen electron proton condensates free energy". Results used:
- [arXiv cond-mat/0410408](https://arxiv.org/abs/cond-mat/0410408), the original paper, which sets up the GL model for liquid metallic hydrogen
- [arXiv cond-mat/0411031](https://arxiv.org/pdf/cond-mat/0411031), the general multi-component GL free energy
- [arXiv cond-mat/0508286](https://arxiv.org/pdf/cond-mat/0508286), the Monte Carlo study reporting a metallic superfluid
