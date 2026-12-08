# A metallic hydrogen liquid with both condensates has two positive equilibrium densities and a two-part condensation energy

- Hypothesis: #91 Metallic hydrogen is a superconducting superfluid ([file](../../hypotheses/091-metallic-hydrogen-is-a-superconducting-superfluid.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [091-a-metallic-hydrogen-liquid-with-both-condensates-has-two-pos-try1.lean](091-a-metallic-hydrogen-liquid-with-both-condensates-has-two-pos-try1.lean)

## Result
For any model of dense hydrogen in which the hypothesis holds, there is a state that meets all of these conditions:
- pressure of at least 1 Mbar;
- positive temperature;
- liquid and metallic.

In that state the following hold:
1. The electron superfluid density `ρe = -αe/βe` is strictly positive, and so is the proton superfluid density `ρp = -αp/βp`.
2. These two densities together minimise the total homogeneous Ginzburg–Landau free energy over all pairs of non-negative densities.
3. The minimum free energy equals `-(αe²/(2βe) + αp²/(2βp))`.
4. Each species makes its own strictly positive contribution to this condensation energy.

So the condensed two-component liquid is the true thermodynamic ground state of the homogeneous model, not just a non-trivial one. Both the electrons and the protons lower the energy, and the amount each lowers it can be computed exactly.

## How it follows from the hypothesis
1. The hypothesis gives a state (P, T) with P ≥ 10¹¹ Pa and T > 0. In that state the system is liquid and metallic, and the GL functional of each species is not minimised at ρ = 0.
2. (`alpha_neg_of_condensed`) If β > 0 and α ≥ 0, then `αρ + (β/2)ρ² ≥ 0 = f(0)` for every ρ ≥ 0, so ρ = 0 would be the minimiser. Since it is not, condensation forces αe < 0 and αp < 0.
3. Since α < 0 and β > 0, the candidate density `-α/β` is strictly positive for each species.
4. (`glFree_at_min`) Substituting into the functional gives `f(-α/β) = -α²/(2β)`.
5. (`min_le`) Completing the square gives `f(σ) - f(-α/β) = (β/2)(σ + α/β)² ≥ 0` for every σ. So `-α/β` is the global minimiser. Adding the electron and proton inequalities gives the two-component minimum.
6. (`energy_pos`) Since α < 0, α² > 0, so each condensation energy `α²/(2β)` is strictly positive. Adding the two values from step 4 gives the total free energy formula.

## Why the hypothesis is needed
Take a world where hydrogen is never liquid (the same one used in `notAlways`). The Result asks for a liquid state, so it fails there (`needs`).

The converse also holds (`reverse`). A positive density `-α/β` with β > 0 forces α < 0. Then `f(-α/β) = -α²/(2β) < 0 = f(0)`, so ρ = 0 is not the minimum and the species is condensed. The Result is therefore equivalent to the hypothesis: it adds the explicit equilibrium densities and the exact condensation energy, without weakening anything.

```lean
/-- Equilibrium superfluid density of a condensate with GL coefficients `α`, `β`. -/
def condDensity (α β : ℝ) : ℝ := -α / β

/-- Condensation energy density gained by one condensate. -/
def condEnergy (α β : ℝ) : ℝ := α ^ 2 / (2 * β)

/-- Total homogeneous GL free energy of the electron and proton condensates. -/
def twoF (w : World) (P T σe σp : ℝ) : ℝ :=
  glFree (w.αe P T) (w.βe P T) σe + glFree (w.αp P T) (w.βp P T) σp

def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    0 < condDensity (w.αe P T) (w.βe P T) ∧
    0 < condDensity (w.αp P T) (w.βp P T) ∧
    (∀ σe σp : ℝ, 0 ≤ σe → 0 ≤ σp →
      twoF w P T (condDensity (w.αe P T) (w.βe P T)) (condDensity (w.αp P T) (w.βp P T))
        ≤ twoF w P T σe σp) ∧
    twoF w P T (condDensity (w.αe P T) (w.βe P T)) (condDensity (w.αp P T) (w.βp P T))
      = -(condEnergy (w.αe P T) (w.βe P T) + condEnergy (w.αp P T) (w.βp P T)) ∧
    0 < condEnergy (w.αe P T) (w.βe P T) ∧
    0 < condEnergy (w.αp P T) (w.βp P T)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English description of Result is accurate. The Result asks for a liquid, metallic state with P ≥ 10¹¹ Pa and T > 0 in which:
  - both densities −α/β are positive;
  - the pair of densities minimises the sum of the two decoupled free energies over non-negative densities;
  - the minimum free energy is −(αe²/2βe + αp²/2βp);
  - each condensation energy is positive.

  The English adds two things that are not in Result: "For any model in which the hypothesis holds" and "Result is equivalent to the hypothesis". These describe the side theorems `needs` and `reverse`, not Result itself, so they don't overstate it. "True thermodynamic ground state" is limited to "the homogeneous model", which is honest.
- **FROM_WILD:** NO. The hypothesis is used only to get the existence of some (P, T) and the signs αe < 0 and αp < 0. Everything else is textbook algebra on a quartic Ginzburg–Landau polynomial: α + βρ = 0 gives the minimiser, completing the square gives the minimum, and −α²/2β is the standard condensation energy. The `World` structure says the two homogeneous free energies are separate. So the "two-component" minimum is just two copies of the one-component fact added together. None of the physics that makes Babaev–Sudbø–Ashcroft interesting is used, because the model contains none of it:
  - the shared gauge field;
  - the mass ratio (`me` and `mp` are unused);
  - composite vortices;
  - the superconductor→superfluid transition in a magnetic field.

  The Result restates "both species condensed" with the condensed values written out explicitly. The authors' own `reverse` lemma shows that, given the liquid/metal/P/T conjuncts, the two statements are equivalent.
- **NOVELTY:** Uniform-state Ginzburg–Landau minimisation (ρ = −α/β, f_min = −α²/2β) is standard textbook material. Applying it to two decoupled condensates of liquid metallic hydrogen is the starting point of Babaev, Sudbø and Ashcroft's two-component model (Nature 431, 666 (2004)), not a new result. Their actual nontrivial claims (vortex-lattice melting, a metallic superfluid, 3D XY universality) are not captured here.
- **Verdict:** Not worth keeping. It is a decorative wrapper around completing the square.
- **Search run:** "Babaev Sudbo Ashcroft superconductor to superfluid phase transition liquid metallic hydrogen two-component Ginzburg-Landau".
- **Sources:**
  - [arXiv cond-mat/0410408](https://arxiv.org/abs/cond-mat/0410408)
  - [APS March Meeting 2005 abstract](https://archive.aps.org/mar/2005/b32/10)
  - [Nature 431 (2004) via RePEc](https://ideas.repec.org/a/nat/nature/v431y2004i7009d10.1038_nature02910.html)
  - [Smørgrav et al., cond-mat/0508286](https://arxiv.org/pdf/cond-mat/0508286)
  - [Smørgrav et al., cond-mat/0411031](https://arxiv.org/pdf/cond-mat/0411031)
  - [Babaev & Ashcroft, 0706.2411](https://arxiv.org/pdf/0706.2411)
