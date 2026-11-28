# Megabar hydrogen has vortices whose magnetic flux is a strict fraction of a flux quantum, and the electron and proton fractions add up to exactly one

- Hypothesis: #91 Metallic hydrogen is a superconducting superfluid ([file](../../hypotheses/091-metallic-hydrogen-is-a-superconducting-superfluid.md), [Lean](../../formal/H091.lean))
- Date: 2026-11-28
- Status: REJECTED
- Lean: [091-megabar-hydrogen-has-vortices-whose-magnetic-flux-is-a-stric-try3.lean](091-megabar-hydrogen-has-vortices-whose-magnetic-flux-is-a-stric-try3.lean)

## Result
Suppose hydrogen is in the hypothesised state. Then there is a pressure of at least 1 Mbar and a positive temperature at which the following holds. Wind the electron condensate's phase once around a vortex and leave the proton phase fixed. Exactly one value of the enclosed flux makes the electric supercurrent far from the core vanish. That flux is strictly between 0 and minus one flux quantum. In the same way, a vortex with a single winding in the proton condensate traps a unique flux strictly between 0 and plus one quantum. The two magnitudes always add up to exactly one flux quantum. So the usual rule that flux comes in whole quanta fails for both kinds of elementary vortex.

Explicitly, in units of the flux quantum, Φe = −a/(a+b) and Φp = b/(a+b). Here a = ρe/me and b = ρp/mp are the phase stiffnesses of the two condensates, and ρ is the equilibrium Ginzburg–Landau density.

## How it follows from the hypothesis
1. **Condensed means positive density (`density_pos`).** If ρ = 0 does not minimise f(ρ) = αρ + (β/2)ρ² on ρ ≥ 0, then some σ ≥ 0 has f(σ) < 0. With β > 0 this forces α < 0, so the equilibrium density max(0, −α/β) is positive.
2. **Both stiffnesses are positive (`main`).** The hypothesis says both species are condensed. By step 1 and positive masses, a = ρe/me > 0 and b = ρp/mp > 0.
3. **Solving for the screening flux (`screening_exists`).** The electric supercurrent of species with charges −1 and +1, phase windings ge and gp, and enclosed flux Φ is −a(ge + Φ) + b(gp − Φ). When a + b > 0, the far-field current vanishes for exactly one Φ, namely (b·gp − a·ge)/(a+b). Uniqueness comes from (Φ′ − Φ)(a+b) = 0.
4. **The bounds (`flux_pair`).** For the electron vortex (1, 0), Φe·(a+b) = −a. With a > 0 and b > 0 this gives −1 < Φe < 0. For the proton vortex (0, 1), Φp·(a+b) = b, which gives 0 < Φp < 1. Then (Φp − Φe − 1)(a+b) = 0, so Φp − Φe = 1.

## Why the hypothesis is needed
Take a world where the electrons are condensed but the protons are not (αp = 1, so ρp = 0 and b = 0). That is an ordinary superconductor. There the far-field current is −a(1 + Φ), so the only screening flux for an electron vortex is Φ = −1, a whole flux quantum. The strict inequality −1 < Φe fails, so Result fails (`needs`).

The fraction comes from the second, oppositely charged condensate. It sits strictly inside (0, 1) only because both species are condensed at once, which is exactly the wild claim.

```lean
/-- Equilibrium condensate density: the minimiser of `glFree α β` on `ρ ≥ 0`. -/
def eqDensity (α β : ℝ) : ℝ := max 0 (-α / β)

/-- Phase stiffness of the electron condensate, `ρe / me`. -/
def stiffE (w : World) (P T : ℝ) : ℝ := eqDensity (w.αe P T) (w.βe P T) / w.me

/-- Phase stiffness of the proton condensate, `ρp / mp`. -/
def stiffP (w : World) (P T : ℝ) : ℝ := eqDensity (w.αp P T) (w.βp P T) / w.mp

/-- Far-field electric supercurrent around a vortex where the electron condensate
    (charge −1, stiffness `a`) winds `ge` times and the proton condensate
    (charge +1, stiffness `b`) winds `gp` times, with enclosed flux `Φ`
    (in flux-quantum units, e = ħ = 1). -/
def chargeCurrent (a b ge gp Φ : ℝ) : ℝ := -a * (ge + Φ) + b * (gp - Φ)

/-- `Φ` is the unique enclosed flux for which the far-field current vanishes. -/
def ScreeningFlux (a b ge gp Φ : ℝ) : Prop :=
  chargeCurrent a b ge gp Φ = 0 ∧ ∀ Φ' : ℝ, chargeCurrent a b ge gp Φ' = 0 → Φ' = Φ

/-- At megabar pressure and positive temperature, the elementary electron vortex
    and the elementary proton vortex each trap a uniquely determined, strictly
    fractional flux, and the two magnitudes add up to exactly one flux quantum. -/
def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧
    ∃ Φe Φp : ℝ, ScreeningFlux (stiffE w P T) (stiffP w P T) 1 0 Φe ∧
      ScreeningFlux (stiffE w P T) (stiffP w P T) 0 1 Φp ∧
      -1 < Φe ∧ Φe < 0 ∧ 0 < Φp ∧ Φp < 1 ∧ Φp - Φe = 1
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English mostly matches the Result. It gives the right existential pressure and temperature, the unique screening flux for the (1,0) and (0,1) windings, Φe in (−1,0), Φp in (0,1), Φp − Φe = 1, and the explicit formulas Φe = −a/(a+b) and Φp = b/(a+b). Two things go slightly too far. The title says hydrogen "has vortices", but the Result never says vortices exist or are stable; it only computes the flux at which a given winding has zero far-field current. And "always add up" is only true at the one point the Result picks. Neither changes the content, so YES.
- **FROM_WILD.** The Result never uses `isLiquid` or `isMetal`. The only thing it takes from the hypothesis is that both GL condensates have α < 0, which gives a > 0 and b > 0. Everything after that is one line of algebra on a current formula (`chargeCurrent`) that is itself a modelling choice: two oppositely charged condensates sharing one gauge field. In any such model, fractional flux follows automatically once both densities are nonzero. That is a known feature of the model, not something that depends on hydrogen being a liquid or metallic. The `needs` counterexample only shows that you need two condensates, which is the model's definition rather than evidence for the wild claim. So NO.
- **NOVELTY.** Already published. Babaev (2002) showed that vortices in two-component superconductors carry flux Φ0·(|ψi|²/mi)/Σ(|ψj|²/mj), which is exactly the a/(a+b) form here. Babaev, Sudbø and Ashcroft (2004) apply this to liquid metallic hydrogen with electron and proton condensates. Later papers work out fractional vortices in this system: field delocalisation and flux inversion (2009), and an experiment to detect fractional flux after a thermal quench in a diamond anvil cell (2005). The Result restates that known formula.
- Search: "Babaev fractional flux vortices metallic hydrogen electron proton condensate flux quantum fraction".

Sources:
- [Babaev, Vortices with fractional flux in two-gap superconductors (cond-mat/0111192)](https://arxiv.org/pdf/cond-mat/0111192)
- [Babaev, Sudbø, Ashcroft, A superconductor to superfluid phase transition in liquid metallic hydrogen (cond-mat/0410408)](https://arxiv.org/pdf/cond-mat/0410408)
- [Babaev, Jäykkä, Speight, Magnetic field delocalization and flux inversion in fractional vortices (0903.3339)](https://arxiv.org/pdf/0903.3339)
- [Observability of a projected new state of matter: a metallic superfluid (cond-mat/0507605)](https://arxiv.org/pdf/cond-mat/0507605)
- [arXiv 1008.1194](https://pdf.arxiv.org/pdf/1008.1194)
