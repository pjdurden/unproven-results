# Megabar liquid metallic hydrogen supports fractional flux vortices

- Hypothesis: #91 Metallic hydrogen is a superconducting superfluid ([file](../../hypotheses/091-metallic-hydrogen-is-a-superconducting-superfluid.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [091-megabar-liquid-metallic-hydrogen-supports-fractional-flux-vo-try1.lean](091-megabar-liquid-metallic-hydrogen-supports-fractional-flux-vo-try1.lean)

## Result
Suppose the hypothesis holds. Then there is a state with pressure of at least 1 Mbar and positive temperature where hydrogen is a liquid metal. At that state the equilibrium (Ginzburg–Landau ground state) superfluid densities ρe of the electrons and ρp of the protons satisfy

0 < f < 1, with f = (ρe/me) / (ρe/me + ρp/mp).

In a two-component charged condensate whose components share one gauge field, f is the fraction of the flux quantum carried by a vortex that winds only the electron condensate. The remaining fraction 1 − f goes to a vortex that winds only the proton condensate. So the result says that megabar liquid metallic hydrogen has vortices carrying a strictly fractional flux quantum. Neither type of single-component vortex carries a whole quantum or zero flux. An ordinary single-condensate superconductor cannot do this: there f is 0 or 1.

## How it follows from the hypothesis
1. `alpha_neg`: if a condensate with β > 0 is condensed, then α < 0. If α ≥ 0, then α σ + (β/2) σ² ≥ 0 for every σ ≥ 0. That makes ρ = 0 a minimiser, which contradicts condensation.
2. `minimizer`: for β > 0, the free energy satisfies f(σ) − f(−α/β) = (β/2)(σ + α/β)² ≥ 0. So ρ* = −α/β is a global minimiser.
3. `ground_pos`: from steps 1 and 2, ρ* = −α/β > 0 is a ground state on ρ ≥ 0.
4. The hypothesis gives a megabar liquid metal state where both species are condensed. Steps 1 to 3, applied to each species, give ground-state densities ρe > 0 and ρp > 0.
5. `frac_bounds`: since me > 0 and mp > me > 0, both stiffnesses ρe/me and ρp/mp are strictly positive. That forces 0 < f < 1.
6. (Converse, `reverse`.) 0 < f forces ρe > 0, and then f < 1 forces ρp > 0. A ground state with positive density means the species is condensed (`condensed_of_ground`). If ρ = 0 were also a minimiser, comparing f(0), f(ρ) and f(ρ/2) gives βρ² ≤ 0, which is impossible. So the Result is equivalent to the Hypothesis.

## Why the hypothesis is needed
Take a world where the megabar state is never a liquid, as in an ordinary metallic solid. Then no state meets the "liquid metal at ≥ 1 Mbar" requirement, so the Result fails. More generally, if either species is uncondensed, its ground-state density is 0. Then f is exactly 0 or 1 (or 0/0), never strictly between. The fraction is strictly fractional only when the wild part of the claim holds: both condensates coexist in the liquid.

```lean
/-- `ρ` is an equilibrium (ground-state) superfluid density for GL coefficients `α, β`. -/
def IsGLGround (α β ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ∀ σ : ℝ, 0 ≤ σ → glFree α β ρ ≤ glFree α β σ

/-- Fraction of the flux quantum carried by a vortex winding only the electron
    condensate in a two-component charged condensate with shared gauge field. -/
def fluxFraction (me mp ρe ρp : ℝ) : ℝ := (ρe / me) / (ρe / me + ρp / mp)

def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    ∃ ρe ρp : ℝ, IsGLGround (w.αe P T) (w.βe P T) ρe ∧
      IsGLGround (w.αp P T) (w.βp P T) ρp ∧
      0 < fluxFraction w.me w.mp ρe ρp ∧ fluxFraction w.me w.mp ρe ρp < 1
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The math in the English matches the Result: ground-state densities ρe and ρp exist with 0 < f < 1. The physics claims go further. Lean never models vortices, winding, the gauge field or flux quantisation. "fluxFraction" is just a name given to a ratio, so "supports fractional flux vortices" comes from a docstring, not from anything proved. The Result also doesn't check that ρe/me is the right stiffness. A real two-component model has charge and effective-mass factors and possibly a drag term. The line about an ordinary single-condensate superconductor is never formalised. And because the Lean coefficients don't depend on P and T in any physical way, "liquid metal" and "megabar" are just free predicates and a number. The English claims more than Result proves.
- **FROM_WILD:** The Result is a restatement of the Hypothesis. The write-up itself proves the converse (`reverse`): Result ⇔ Hypothesis. The only step from one to the other is textbook Ginzburg–Landau maths. If β > 0 and the state is condensed, then α < 0 and the minimum is at ρ* = −α/β > 0. Two positive terms then give a ratio strictly between 0 and 1. The liquid, metal and pressure conditions are passed through unchanged. Nothing new follows from the wild part. It is the same claim with "both condensed" rewritten as "both densities are positive".
- **NOVELTY:** This is well known. Fractional flux vortices in two-component charged condensates, with liquid metallic hydrogen as the main example, are standard Babaev work: cond-mat/0201547 (2002), and Babaev–Sudbø–Ashcroft, Nature 2004 (cond-mat/0410408). The flux fraction depends on the ratio of the two stiffnesses, roughly ρe/me against ρp/mp; that is the formula used here. Later papers include Babaev–Jäykkä–Speight on field delocalisation and flux inversion (0903.3339) and Silaev on partial vortex penetration in liquid metallic hydrogen (1008.1194).
- Verdict: not worth keeping. It is a renamed restatement of the hypothesis, and its physical meaning was published over 20 years ago.

Sources:
- [Babaev, Sudbø, Ashcroft, cond-mat/0410408](https://pdf.arxiv.org/pdf/cond-mat/0410408)
- [Babaev, cond-mat/0201547](https://arxiv.org/pdf/cond-mat/0201547v5)
- [Babaev, Jäykkä, Speight, 0903.3339](https://arxiv.org/pdf/0903.3339)
- [Silaev, 1008.1194](https://web3.arxiv.org/abs/1008.1194)
- [arXiv 1403.3373](https://www.arxiv.org/pdf/1403.3373)
