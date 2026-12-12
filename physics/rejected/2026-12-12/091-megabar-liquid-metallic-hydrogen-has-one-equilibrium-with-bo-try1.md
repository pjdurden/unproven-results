# Megabar liquid metallic hydrogen has one equilibrium, with both electrons and protons condensed

- Hypothesis: #91 Metallic hydrogen is a superconducting superfluid ([file](../../hypotheses/091-metallic-hydrogen-is-a-superconducting-superfluid.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [091-megabar-liquid-metallic-hydrogen-has-one-equilibrium-with-bo-try1.lean](091-megabar-liquid-metallic-hydrogen-has-one-equilibrium-with-bo-try1.lean)

## Result
There is a thermodynamic state of hydrogen at a pressure of at least 1 Mbar and a positive temperature, where the hydrogen is a metallic liquid, with this property: the joint homogeneous Ginzburg–Landau free energy

F(ρe, ρp) = fe(ρe) + fp(ρp), with ρe, ρp ≥ 0,

has exactly one global minimiser, and at that minimiser both densities are strictly positive. Every other admissible pair (σe, σp) has strictly higher free energy. These other pairs include the normal state (0,0), the pure electronic superconductor (ρe,0) and the pure protonic superfluid (0,ρp). So the equilibrium is one fixed two-component condensate. It is not a degenerate family of states, and no partial condensate competes with it. The minimiser is ρe = −αe/βe and ρp = −αp/βp.

The converse also holds: such a state implies the hypothesis. So the result says the same thing as the claim, but in terms of global energetics instead of a separate condensation test for each species.

## How it follows from the hypothesis
1. `gl_sq`: completing the square gives f(σ) = f(−α/β) + (β/2)(σ + α/β)² whenever β > 0.
2. `gl_le` and `gl_strict`: from step 1, −α/β is the global minimiser of f on all of ℝ, and it is the only one.
3. `neg_of_condensed`: if a species is condensed and β > 0, then α < 0. Otherwise f(σ) ≥ 0 = f(0) for every σ ≥ 0, so ρ = 0 would be a minimiser, which contradicts condensation.
4. The hypothesis gives a megabar liquid-metal state where both species are condensed. By step 3, αe < 0 and αp < 0 there. So ρe = −αe/βe > 0 and ρp = −αp/βp > 0.
5. Take any admissible (σe, σp) different from (ρe, ρp). At least one coordinate differs from its minimiser. That coordinate's term is strictly larger (step 2), and the other term is at least as large (step 2). So F(σe, σp) > F(ρe, ρp).
6. Reverse direction: if ρe > 0 is the unique minimiser's electron density, then F(ρe, ρp) < F(0, ρp), so fe(ρe) < fe(0). That means ρ = 0 does not minimise fe, so the electrons are condensed. The protons work the same way.

## Why the hypothesis is needed
Take a world where hydrogen is never a liquid. Result asks for a liquid state, so it fails there, even though the GL coefficients are the same ones that made `sat` work. Without the hypothesis, nothing makes the condensed liquid metal exist at megabar pressure. The reverse theorem shows that Result is exactly as strong as the hypothesis.

```lean
/-- The joint homogeneous free energy of the two condensates has a unique global
    minimiser on the admissible quadrant, and both of its densities are strictly positive. -/
def UniqueTwoCondensateEquilibrium (αe βe αp βp : ℝ) : Prop :=
  ∃ ρe ρp : ℝ, 0 < ρe ∧ 0 < ρp ∧
    ∀ σe σp : ℝ, 0 ≤ σe → 0 ≤ σp → (σe, σp) ≠ (ρe, ρp) →
      glFree αe βe ρe + glFree αp βp ρp < glFree αe βe σe + glFree αp βp σp

def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    UniqueTwoCondensateEquilibrium (w.αe P T) (w.βe P T) (w.αp P T) (w.βp P T)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English says more than Result does. Result only says there is a strict global minimiser and both of its densities are positive. The English adds the explicit formula ρe = −αe/βe, ρp = −αp/βp, which is not in Result. It also says "the converse also holds", which is a separate theorem, not part of Result. Talk of "one fixed two-component condensate" and "no partial condensate competes" is fair commentary on strict minimality, but the extra formula and the converse are not in the statement. Since the rule is "no more", that is NO.
- **FROM_WILD:** Result is the Hypothesis restated. The write-up itself says the two are equivalent. The only link between them is completing the square for a decoupled quadratic, f(σ) = f(−α/β) + (β/2)(σ + α/β)² with β > 0. That is textbook Ginzburg–Landau mean-field algebra: condensation happens exactly when α < 0, and the density is then −α/β. The "wild" content (a megabar liquid metal in which both species are condensed) is passed straight through, existential and all, with the same P, T, isLiquid and isMetal. Nothing about protons and electrons condensing in the same liquid gets used. It would work the same for any two decoupled condensates. The headline consequence, a magnetic field driving a superconductor-to-superfluid transition, never appears. In short, the hypothesis is used only by unpacking it, and the rest follows from the model's assumptions (β > 0, the homogeneous free energies are decoupled). This is a reformulation, not a result.
- **NOVELTY:** Babaev, Sudbø and Ashcroft model this system as a two-component GL theory with one scalar field each for electrons and protons and no Josephson coupling. With that setup, the uniform minimiser |ψ_i|² = −α_i/β_i for α_i < 0 is standard GL theory and is implicit in their paper and in the follow-ups on the two-component GL model.
- Searched for: "Babaev Sudbo Ashcroft two-component Ginzburg-Landau metallic hydrogen superconducting superfluid".
- **Verdict:** Not worth keeping. It is a tautological repackaging of the hypothesis plus a completing-the-square lemma.

Sources:
- [Babaev, Sudbø, Ashcroft, arXiv:cond-mat/0410408](https://arxiv.org/abs/cond-mat/0410408)
- [Same paper, PDF](https://pdf.arxiv.org/pdf/cond-mat/0410408)
- [APS March Meeting 2005 abstract](https://archive.aps.org/mar/2005/b32/10)
- [Smørgrav et al., cond-mat/0508286](https://arxiv.org/pdf/cond-mat/0508286)
- [cond-mat/0411761](https://arxiv.org/pdf/cond-mat/0411761)
- [cond-mat/0507605](https://web3.arxiv.org/pdf/cond-mat/0507605)
- [arXiv:0903.3339](https://web3.arxiv.org/pdf/0903.3339)
