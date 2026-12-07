# A Megabar Liquid Metal State with Vortices Carrying Non-Integer Magnetic Flux

- Hypothesis: #91 Metallic hydrogen is a superconducting superfluid ([file](../../hypotheses/091-metallic-hydrogen-is-a-superconducting-superfluid.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [091-a-megabar-liquid-metal-state-with-vortices-carrying-non-inte-try3.lean](091-a-megabar-liquid-metal-state-with-vortices-carrying-non-inte-try3.lean)

## Result

Under the hypothesis, some state of hydrogen has all of the following at once:

- pressure P ≥ 1 Mbar and temperature T > 0;
- liquid and metallic;
- equilibrium condensate densities ρe and ρp, each one minimising its own Ginzburg–Landau free energy on ρ ≥ 0.

At that state, a vortex that winds only the electron condensate carries magnetic flux that is not an integer multiple of the flux quantum. The same holds for a vortex that winds only the proton condensate.

How flux is counted: in the London picture of two charged condensates with phase stiffnesses ρe/me and ρp/mp, a vortex with windings (ne, np) carries this many flux quanta:

  Φ/Φ0 = (ne·ρe/me + np·ρp/mp) / (ρe/me + ρp/mp)

Windings are counted so that the composite (1,1) vortex carries exactly one quantum. The result says Φ/Φ0 is not an integer for (1,0) or for (0,1).

The converse also holds. If some megabar liquid-metal state has equilibrium densities for which both single-component vortices carry non-integer flux, then the hypothesis follows. So within this model, fractional flux quantisation in megabar liquid metallic hydrogen is equivalent to electrons and protons being condensed together. A single-condensate superconductor, or a metal with no condensate, only has integer-flux vortices.

## How it follows from the hypothesis

1. The hypothesis gives a state (P, T) with P ≥ 10¹¹ Pa, T > 0, liquid and metallic, where `GLCondensed` holds for both species.
2. Lemma `condensed_imp_neg`: since β > 0, `GLCondensed α β` forces α < 0. If α ≥ 0, then ασ + (β/2)σ² ≥ 0 = f(0) for every σ ≥ 0, so ρ = 0 would be a minimiser.
3. Lemma `equilibrium_of_neg`: when α < 0, the density ρ* = −α/β > 0 is a global minimiser on ρ ≥ 0. This uses the identity f(σ) − f(ρ*) = (β/2)(σ − ρ*)², which relies on βρ* = −α.
4. Both stiffnesses ρe*/me and ρp*/mp are positive, using me > 0 and mp > me > 0.
5. Lemmas `flux10` and `flux01`: the single-component vortex fluxes are a/(a+b) and b/(a+b), where a and b are the two stiffnesses.
6. With a, b > 0, each fraction lies strictly between 0 and 1. Lemma `frac_not_int`: a real number strictly between 0 and 1 is not an integer.
7. Theorem `reverse`:
   - If ρe = 0, the electron-vortex flux is exactly 0, an integer. If ρp = 0, the same is true of the proton-vortex flux. So both equilibrium densities are positive.
   - Lemma `pos_equilibrium_neg`: a positive minimiser forces α < 0. Otherwise f(ρ) > 0 = f(0), which contradicts minimality.
   - Lemma `neg_imp_condensed`: α < 0 gives `GLCondensed`, because f(−α/β) = α(−α/β)/2 < 0.

## Why the hypothesis is needed

The content that matters is that both species are condensed at the same megabar liquid-metal state. Take a world where hydrogen is liquid and metallic at every pressure and temperature, and protons can condense, but the electron coefficient αe = 1 > 0. Then every equilibrium has ρe = 0, and the electron-winding vortex carries exactly 0 flux quanta, which is an integer. Formally, `reverse` turns the Result into the Hypothesis, and in this world `GLCondensed` fails for the electrons, so the Result fails. Being liquid, metallic and at megabar pressure does not produce fractional flux. Only coexisting electron and proton condensates do.

```lean
/-- `ρ` is an equilibrium density: it minimises the GL free energy on `ρ ≥ 0`. -/
def GLEquilibrium (α β ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ∀ σ : ℝ, 0 ≤ σ → glFree α β ρ ≤ glFree α β σ

/-- Magnetic flux, in units of the flux quantum, carried by a vortex with phase windings
    `ne` (electron condensate) and `np` (proton condensate) in a two-component London
    superconductor with phase stiffnesses `ρe/me` and `ρp/mp`. Windings are counted so
    that the composite vortex `(1,1)` carries exactly one quantum. -/
def fluxNumber (me mp ρe ρp : ℝ) (ne np : ℤ) : ℝ :=
  ((ne : ℝ) * (ρe / me) + (np : ℝ) * (ρp / mp)) / (ρe / me + ρp / mp)

def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    ∃ ρe ρp : ℝ, GLEquilibrium (w.αe P T) (w.βe P T) ρe ∧
      GLEquilibrium (w.αp P T) (w.βp P T) ρp ∧
      ∀ n : ℤ, fluxNumber w.me w.mp ρe ρp 1 0 ≠ n ∧ fluxNumber w.me w.mp ρe ρp 0 1 ≠ n
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English text says more than the Lean `Result` does.
  - It claims "the converse also holds," calls the two statements equivalent, and says "a single-condensate superconductor, or a metal with no condensate, only has integer-flux vortices." `Result` contains none of this. The converse is a separate theorem (`reverse`), not part of `Result`.
  - The "why the hypothesis is needed" section is also outside `Result`.
  - The phrase "carries magnetic flux" is misleading. `fluxNumber` is a formula written in by hand, not a flux derived from the London equations. The "magnetic field turns a superconductor into a superfluid" idea in the hypothesis is never formalised.
- **FROM_WILD.** This is a restatement, not a consequence.
  - The two-line GL fact (α<0 ⇔ there is a nonzero minimiser ρ* = −α/β) shows that `GLCondensed` for both species just means both equilibrium densities are positive.
  - Given that, `fluxNumber` (1,0) = a/(a+b) and `fluxNumber` (0,1) = b/(a+b), with a, b > 0. Each lies strictly between 0 and 1, so neither is an integer. That is plain algebra applied to a modelling definition.
  - The authors' own `reverse` shows `Result` ⇔ `Hypothesis`. So `Result` is the hypothesis renamed through a definitional encoding.
  - The physically "wild" parts of the hypothesis add nothing. `isLiquid` and `isMetal` are free predicates that are only carried through. The megabar bound and T > 0 are only carried through too. Fractional flux in any two-component London model follows from having two condensates, not from anything about hydrogen.
- **NOVELTY.** Fractional-flux vortices in two-component superconductors are well known. Babaev introduced them in 2002 and explicitly motivated them by electron and proton pairing in liquid metallic hydrogen. The flux fraction Φ/Φ0 = (ρe/me)/(ρe/me + ρp/mp) is the textbook result in those papers. Follow-up work covers stability, flux inversion and surface-stabilised fractional vortices in hydrogen.
- **Verdict.** Not worth keeping. The result is a known textbook formula restated through definitions, and its link to the hypothesis is an equivalence by construction.
- **Search:** "Babaev fractional flux vortices liquid metallic hydrogen two-component superconductor."

Sources:
- [Babaev, Vortices with fractional flux in two-gap superconductors (cond-mat/0111192)](https://arxiv.org/pdf/cond-mat/0111192)
- [Babaev, Sudbø, Ashcroft (cond-mat/0410408)](https://pdf.arxiv.org/pdf/cond-mat/0410408)
- [Magnetic field delocalization and flux inversion in fractional vortices (0903.3339)](https://arxiv.org/pdf/0903.3339)
- [Stable fractional flux vortices in two-component superconductors (1008.1194)](https://arxiv.org/pdf/1008.1194)
- [Multicomponent models incl. liquid metallic deuterium (1403.3373)](https://www.arxiv.org/pdf/1403.3373)
