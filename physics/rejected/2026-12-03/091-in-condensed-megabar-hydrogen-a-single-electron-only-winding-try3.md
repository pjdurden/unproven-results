# In condensed megabar hydrogen, a single electron-only winding traps a fraction of a flux quantum, and this is equivalent to the hypothesis

- Hypothesis: #91 Metallic hydrogen is a superconducting superfluid ([file](../../hypotheses/091-metallic-hydrogen-is-a-superconducting-superfluid.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [091-in-condensed-megabar-hydrogen-a-single-electron-only-winding-try3.lean](091-in-condensed-megabar-hydrogen-a-single-electron-only-winding-try3.lean)

## Result
The model uses units ħ = e = 1, so one flux quantum is a vector-potential shift of 1. Take the London phase-gradient energy of the two charged condensates in dense hydrogen. Let the electron phase wind once and the proton phase not wind at all. The Result says:

There is a pressure of at least 1 Mbar and a positive temperature at which hydrogen is a metallic liquid. At that point the electron and proton densities are Ginzburg–Landau minimisers, and exactly one vector potential `a` minimises the London energy. That `a` lies strictly between −1 and 0. So the flux let through is a fraction of the flux quantum: strictly more than zero and strictly less than one. A one-component superconductor would let through exactly one flux quantum (a = −1). A normal metal, or a species that does not condense, would let through no flux (a = 0).

The Result is also equivalent to the hypothesis (`reverse`). If a strictly fractional, uniquely selected flux is seen at megabar pressure in the metallic liquid, then both species are condensed.

## How it follows from the hypothesis
1. `condensed_neg`: if ρ = 0 is not the GL minimum and β > 0, then α < 0. If instead α ≥ 0, then f(σ) = ασ + βσ²/2 ≥ 0 = f(0) for every σ ≥ 0.
2. `glMin_of`, `isGLMin_of_neg`: when α < 0, ρ* = −α/β > 0 is a GL minimiser, because f(σ) − f(ρ*) = (β/2)(σ − ρ*)².
3. So both equilibrium densities are positive. Since 0 < me < mp, both stiffnesses ce = ρe/me and cp = ρp/mp are positive.
4. `frac_min`: with only the electron winding, the energy is E(a) = ce(1+a)² + cp a². Set a* = −ce/(ce+cp). Since (ce+cp)a* = −ce, we get E(b) − E(a*) = (ce+cp)(b − a*)². So a* is the strict unique minimiser. Because both stiffnesses are positive, −1 < a* < 0.
5. `main` combines these steps at the megabar liquid metallic point that the hypothesis supplies.
6. `reverse`: if the unique minimiser lies strictly inside (−1, 0), neither density can be zero. If ρe = 0, then b = 0 gives energy 0, which no other point can beat. If ρp = 0, then b = −1 gives energy 0 in the same way. A positive GL minimiser forces α < 0 (`pos_of_min`), and α < 0 gives condensation (`condensed_of_neg`).

## Why the hypothesis is needed
In the `needs` world, hydrogen is a metallic liquid at every pressure and temperature, and the protons are condensed. Only the wild part fails: the electrons are not condensed, because αe = +1. The electron density is then forced to be 0. The unwound proton condensate screens all of the vector potential, so any a < 0 costs more energy than a = 0, and no fractional flux exists. The `reverse` theorem shows that the fractional flux holds exactly when both condensates coexist in the megabar metallic liquid.

```lean
/-- London phase-gradient energy density of the two condensates (ħ = e = 1):
    electrons (charge −1) with phase gradient `ue`, protons (charge +1) with
    phase gradient `up`, both coupled to the shared vector potential `a`. -/
def londonEnergy (w : World) (ρe ρp ue up a : ℝ) : ℝ :=
  ρe / w.me * (ue + a) ^ 2 + ρp / w.mp * (up - a) ^ 2

/-- `ρ` is an equilibrium (global GL minimiser on `ρ ≥ 0`) density. -/
def IsGLMin (α β ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ∀ σ : ℝ, 0 ≤ σ → glFree α β ρ ≤ glFree α β σ

/-- With a unit winding of the electron phase only (`ue = 1`, `up = 0`), the
    London energy has a unique minimising vector potential `a`, and the trapped
    flux `-a` (in flux quanta) is strictly fractional: `-1 < a < 0`. -/
def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    ∃ ρe ρp : ℝ, IsGLMin (w.αe P T) (w.βe P T) ρe ∧ IsGLMin (w.αp P T) (w.βp P T) ρp ∧
      ∃ a : ℝ, -1 < a ∧ a < 0 ∧
        ∀ b : ℝ, b ≠ a → londonEnergy w ρe ρp 1 0 a < londonEnergy w ρe ρp 1 0 b
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The Lean `Result` only says this: there is a point at ≥1 Mbar and T > 0 where hydrogen is a metallic liquid. At that point the GL-minimising densities give a unique London-energy minimiser `a` with −1 < a < 0. The English claim adds that this is equivalent to the hypothesis. That is a separate `reverse` theorem, and it is not part of `Result`, so the English claims more than `Result` states. The physics wording is also loose. Calling −a the "trapped flux" assumes a single-loop, uniform-gradient London picture. The model is 0-dimensional: it has no geometry, no vortex core and no penetration depth. The line about a "one-component superconductor" lying at a = −1 is commentary, not something the theorem states.
- **FROM_WILD:** The proof is a weighted average of two positive stiffnesses. With E(a) = ce(1+a)² + cp·a², the minimiser is a* = −ce/(ce+cp). It lies in (−1, 0) exactly when ce > 0 and cp > 0. The hypothesis is only used to get "both GL minimisers are positive" (α < 0 together with β > 0 gives ρ* = −α/β > 0). That is the hypothesis restated, not a consequence of it. `isLiquid` and `isMetal` are free, uninterpreted predicates. They are just carried through, and so is the pressure bound. Nothing about hydrogen, megabar pressure, the liquid state or the metallic state enters the mathematics. The result is a modelling identity that holds for any two-component London model with two positive stiffnesses. The `needs` world shows only that if one stiffness is set to zero, the fraction is no longer strictly inside (−1, 0). Rejection on this point is clear-cut.
- **NOVELTY:** This exact formula is in the hypothesis's own source paper. Babaev, Sudbø and Ashcroft (cond-mat/0410408) give the flux of an electronic vortex as Φ₀·(|Ψe|²/me)/(|Ψe|²/me + |Ψp|²/mp). It goes back further to Babaev 2002 (cond-mat/0111192), which covers fractional-flux vortices in two-gap superconductors and liquid metallic hydrogen. Later work: Babaev, Jäykkä and Speight (0903.3339) and Silaev (1008.1194), on partial vortex penetration as a proton-superconductivity signature. The search was "Babaev fractional flux vortices liquid metallic hydrogen electron proton condensate flux quantum fraction".
- **Verdict:** Not worth keeping. It is a known textbook result from the source paper itself, the hypothesis is only restated, and the wild physical content (liquid, metallic, megabar) is decorative.

Sources:
- [A superconductor to superfluid phase transition in liquid metallic hydrogen (cond-mat/0410408)](https://arxiv.org/pdf/cond-mat/0410408)
- [Vortices with fractional flux in two-gap superconductors and in extended Faddeev model (cond-mat/0111192)](https://arxiv.org/pdf/cond-mat/0111192)
- [Magnetic field delocalization and flux inversion in fractional vortices (0903.3339)](https://arxiv.org/pdf/0903.3339)
- [Silaev, partial vortex penetration (1008.1194)](https://pdf.arxiv.org/pdf/1008.1194)
- [Fractional vortices – Wikipedia](https://www.wikipedia.org/wiki/Fractional_vortices)
