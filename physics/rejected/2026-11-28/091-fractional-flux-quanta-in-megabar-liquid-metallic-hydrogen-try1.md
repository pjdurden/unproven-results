# Fractional flux quanta in megabar liquid metallic hydrogen

- Hypothesis: #91 Metallic hydrogen is a superconducting superfluid ([file](../../hypotheses/091-metallic-hydrogen-is-a-superconducting-superfluid.md), [Lean](../../formal/H091.lean))
- Date: 2026-11-28
- Status: REJECTED
- Lean: [091-fractional-flux-quanta-in-megabar-liquid-metallic-hydrogen-try1.lean](091-fractional-flux-quanta-in-megabar-liquid-metallic-hydrogen-try1.lean)

## Result
There is a state of hydrogen at a pressure of at least 1 Mbar and a temperature above zero in which hydrogen is a metallic liquid. In that state, a vortex that winds only the electron condensate carries a fractional magnetic flux quantum. Its flux fraction is

ν_e = (ρ_e/m_e) / (ρ_e/m_e + ρ_p/m_p)

and it lies strictly between 0 and 1. Here ρ_e and ρ_p are the equilibrium condensate densities of electrons and protons, meaning the densities that minimise the free energy. In an ordinary one-component superconductor, every vortex carries a whole flux quantum. Fractional flux needs two charged condensates that are both nonzero at the same time.

## How it follows from the hypothesis
1. **Equilibrium density.** When β > 0, `eqDensity α β = max 0 (−α/β)` minimises `glFree α β` on ρ ≥ 0 (`glFree_min`). For α < 0, the free energy minus its value at ρ* = −α/β equals (β/2)(σ − ρ*)², which is never negative.
2. **Condensation means α < 0.** When β > 0, `GLCondensed α β` holds exactly when α < 0 (`condensed_iff`). If α ≥ 0, then glFree(σ) ≥ 0 = glFree(0) for every σ ≥ 0. If α < 0, the free energy at r = −α/β is −(β/2)r², which is below zero.
3. **A positive density means α < 0.** When β > 0, `eqDensity α β > 0` holds exactly when α < 0 (`eqDensity_pos_iff`).
4. **When the fraction is strictly between 0 and 1.** Take a, b ≥ 0. Then 0 < a/(a+b) < 1 holds exactly when a > 0 and b > 0 (`frac_iff`).
5. **Putting it together.** The hypothesis gives a megabar metallic liquid state at T > 0 where both species are condensed. Step 2 gives α_e < 0 and α_p < 0. Step 3 gives ρ_e > 0 and ρ_p > 0. Both masses are positive (m_p > m_e > 0), so dividing by them gives a > 0 and b > 0. Step 4 then puts the flux fraction strictly between 0 and 1.
6. **The converse also holds (`reverse`).** If the flux fraction is strictly between 0 and 1, both densities are positive. Then both α's are negative, so both species are condensed. The Result is therefore equivalent to the hypothesis.

## Why the hypothesis is needed
Take a world where hydrogen is a metallic liquid everywhere and the electrons condense but the protons do not (α_p = 1 > 0). Then ρ_p = 0, so ν_e = 1 at every pressure and temperature, and no vortex carries a fractional flux quantum (`needs`). The Result holds only because the protons condense at the same time as the electrons, and that is the wild part of the claim.

```lean
/-- Equilibrium condensate density: the minimiser of `glFree α β` on `ρ ≥ 0`. -/
def eqDensity (α β : ℝ) : ℝ := max 0 (-α / β)

/-- Fraction of a flux quantum carried by a vortex winding only the electron
    condensate, in a two-component condensate of opposite unit charges with
    densities `ρe, ρp` and masses `me, mp`. -/
def fluxFraction (ρe me ρp mp : ℝ) : ℝ := (ρe / me) / (ρe / me + ρp / mp)

/-- There is a megabar, positive-temperature metallic liquid state in which an
    electron-only vortex carries a strictly fractional flux quantum. -/
def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    0 < fluxFraction (eqDensity (w.αe P T) (w.βe P T)) w.me
          (eqDensity (w.αp P T) (w.βp P T)) w.mp ∧
    fluxFraction (eqDensity (w.αe P T) (w.βe P T)) w.me
          (eqDensity (w.αp P T) (w.βp P T)) w.mp < 1
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Match.** The English matches Result. Result defines `fluxFraction` as (ρe/me)/(ρe/me + ρp/mp), evaluated at the equilibrium densities `max 0 (−α/β)`. It asserts the fraction lies strictly between 0 and 1 in a megabar, T > 0, liquid metallic state. The physical reading, that this is the flux carried by a vortex winding only the electron condensate, is built into the definition and is not derived. But the English does not claim more than Result states, so MATCH holds.

**From the wild part.** This fails. The writeup itself proves `reverse`, so Result is logically equivalent to Hypothesis. Once the definitions are unfolded, "both condensates nonzero" becomes "0 < a/(a+b) < 1 for a, b ≥ 0". That is a restatement of the hypothesis, plus two textbook facts about the GL minimiser (condensed iff α < 0, and the minimiser is −α/β). The wild physics (whether protons pair, whether the liquid exists, whether it is metallic) is either an uninterpreted predicate (`isLiquid`, `isMetal`) or a free coefficient. It is not used in any nontrivial way. The `needs` counterexample only shows that the restated condition is not vacuous. No new consequence is derived.

**Novelty.** The fractional flux formula for one-component vortices in a two-component charged condensate is Babaev's own result (PRL 2002, cond-mat/0111192). Babaev, Sudbø and Ashcroft applied it explicitly to electron and proton vortices in liquid metallic hydrogen in the source paper itself (cond-mat/0410408). Babaev and coauthors also extended it in 0903.3339. So the "Result" is the hypothesis's own source content, repackaged. Verdict: discard.

Searches: "Babaev fractional flux vortices liquid metallic hydrogen electron proton condensate"

Sources:
- [A superconductor to superfluid phase transition in liquid metallic hydrogen (cond-mat/0410408)](https://arxiv.org/pdf/cond-mat/0410408)
- [Vortices with fractional flux in two-gap superconductors and in extended Faddeev model (cond-mat/0111192)](https://arxiv.org/pdf/cond-mat/0111192)
- [Magnetic field delocalization and flux inversion in fractional vortices in two-component superconductors (0903.3339)](https://arxiv.org/pdf/0903.3339)
- [Fractional vortices – Wikipedia](https://en.wikipedia.org/wiki/Fractional_vortices)
