# At megabar pressure, the free-energy ground state of the liquid is a two-component condensate, strictly below every single-condensate state

- Hypothesis: #91 Metallic hydrogen is a superconducting superfluid ([file](../../hypotheses/091-metallic-hydrogen-is-a-superconducting-superfluid.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [091-at-megabar-pressure-the-free-energy-ground-state-of-the-liqu-try1.lean](091-at-megabar-pressure-the-free-energy-ground-state-of-the-liqu-try1.lean)

## Result
Take a pressure of at least 1 Mbar and a positive temperature where hydrogen is a metallic liquid. Add the electron and proton Ginzburg–Landau free energies to get the total homogeneous free energy F(ρe, ρp). Then there are equilibrium densities ρe > 0 and ρp > 0 with two properties:

1. (ρe, ρp) minimises F over all physical densities (σe, σp ≥ 0).
2. F(ρe, ρp) is strictly lower than the free energy of every state with only one condensate. That covers both the pure electronic superconductor (σ, 0) and the pure protonic condensate (0, σ), for any σ ≥ 0.

So the ground state cannot be described with one order parameter. Both condensates are needed, and each one lowers the energy on its own. The densities are the explicit values ρ = −α/β for each species.

## How it follows from the hypothesis
1. `glFree_zero`: the uncondensed state costs zero free energy.
2. `condensed_neg`: since β > 0, a condensed species must have α < 0. If α ≥ 0, then ασ + (β/2)σ² ≥ 0 for every σ ≥ 0, so ρ = 0 would be a minimiser, which contradicts condensation.
3. `mul_ratio`: set ρ = −α/β. Then βρ = −α, and ρ > 0 because α < 0 < β.
4. `gl_min`: with βρ = −α, f(σ) − f(ρ) = (β/2)(σ − ρ)² ≥ 0. So ρ is the global minimiser of each species' free energy.
5. `gl_neg`: f(ρ) = −(β/2)ρ² < 0 = f(0). Each condensate strictly lowers the energy.
6. `main`: the hypothesis gives a megabar metallic-liquid state where both species are condensed. Steps 2 to 5 for each species, added together, give the joint minimiser. They also give the strict gap to every state where one species is uncondensed.

## Why the hypothesis is needed
In a world where dense hydrogen is never liquid, no state can satisfy the Result, because the Result asks for a liquid state. In the converse direction (`reverse`), the strict gap to the single-condensate states on its own forces both species to be condensed. So the Result is equivalent to the Hypothesis: it is the same claim restated as a statement about energies.

```lean
/-- Total homogeneous GL free energy of the electron and proton condensates. -/
def totalGL (w : World) (P T ρe ρp : ℝ) : ℝ :=
  glFree (w.αe P T) (w.βe P T) ρe + glFree (w.αp P T) (w.βp P T) ρp

def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    ∃ ρe ρp : ℝ, 0 < ρe ∧ 0 < ρp ∧
      (∀ σe σp : ℝ, 0 ≤ σe → 0 ≤ σp → totalGL w P T ρe ρp ≤ totalGL w P T σe σp) ∧
      (∀ σ : ℝ, 0 ≤ σ →
        totalGL w P T ρe ρp < totalGL w P T 0 σ ∧
        totalGL w P T ρe ρp < totalGL w P T σ 0)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English says more than Result does. (a) It says "the densities are the explicit values ρ = −α/β". Result only asserts that some ρe, ρp > 0 exist, with no closed form. (b) It says "the ground state cannot be described with one order parameter". That is a claim about the order-parameter structure (topology, vortex content), which is what Babaev–Sudbø–Ashcroft actually argue. Result only shows that a sum of two separate scalar functions has its minimum below each one-variable slice. (c) The title says the ground state "of the liquid", but `isLiquid` and `isMetal` are opaque predicates that never interact with the free energy. Because of these extra claims, the answer is NO.
- **FROM_WILD.** The Result is a restatement of the Hypothesis, and the write-up admits this ("the Result is equivalent to the Hypothesis… the same claim restated as a statement about energies"). Everything else is textbook algebra: minimising αρ + (β/2)ρ² with β > 0 gives ρ = −α/β whenever α < 0. The step "strictly below every single-condensate state" is trivial because the model decouples the two condensates: F = f_e(ρe) + f_p(ρp), so turning either condensate off adds a positive amount. The wild content is not used anywhere:
  - The proton condensate is never derived from anything. It is put in by hand through `GLCondensed (αp…)`.
  - There is no gauge field, no charge or mass dependence (`me`, `mp` are unused), and no topology.
  - The literature's key derived prediction (a magnetic field drives the superconductor-to-superfluid transition) does not appear at all.
  - The "megabar" condition is decorative: P ≥ 10¹¹ Pa constrains nothing in the model.
- **NOVELTY.** Using a two-component GL free energy for liquid metallic hydrogen, with both electron and proton condensates, is the starting point of the source paper itself: Babaev, Sudbø, Ashcroft, Nature 431, 666 (2004). The homogeneous minimiser ρ = −α/β is standard GL theory. Search: "Babaev Sudbo Ashcroft two-component Ginzburg-Landau metallic hydrogen superconducting superfluid Nature 2004".
  - https://arxiv.org/abs/cond-mat/0410408
  - https://ideas.repec.org/a/nat/nature/v431y2004i7009d10.1038_nature02910.html
  - https://arxiv.org/abs/cond-mat/0507605 (follow-up PRL proposing experimental probes)
  - https://physics.aps.org/story/v16/st11
- **Verdict:** don't keep it. It is a restatement plus a textbook quadratic minimisation, and the wild physics plays no part.
