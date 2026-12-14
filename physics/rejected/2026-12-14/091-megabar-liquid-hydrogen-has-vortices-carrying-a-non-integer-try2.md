# Megabar liquid hydrogen has vortices carrying a non-integer number of flux quanta, and the electron and proton fractions differ by exactly one quantum

- Hypothesis: #91 Metallic hydrogen is a superconducting superfluid ([file](../../hypotheses/091-metallic-hydrogen-is-a-superconducting-superfluid.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [091-megabar-liquid-hydrogen-has-vortices-carrying-a-non-integer-try2.lean](091-megabar-liquid-hydrogen-has-vortices-carrying-a-non-integer-try2.lean)

## Result
Suppose the hypothesis holds. Then there is a state with P ≥ 1 Mbar, T > 0, liquid and metallic, with equilibrium condensate densities ρe > 0 and ρp > 0. Each density globally minimises its own Ginzburg–Landau free energy. In this state:

- A vortex in which only the electron pair phase winds once has exactly one flux value Φe at which the far-field supercurrent vanishes. Φe is not an integer number of flux quanta h/2e.
- The same holds for a vortex in which only the proton pair phase winds once. Its flux Φp is also not an integer.
- The two fractions differ by exactly one quantum: Φp − Φe = 1.

In a one-component superconductor, zero far-field current forces the enclosed flux to be an integer multiple of h/2e. A material with both condensates breaks this rule for its elementary vortices. Integer quantisation comes back only for the composite vortex.

The far-field current is the London expression for a pair condensate of charge q, J ∝ (qρ/m)(ħ∇θ − qA), summed over the electron pairs (q = −2e) and the proton pairs (q = +2e). Along a loop far from the core, ∮∇θ = 2πn and ∮A = Φ. Measuring Φ in units of h/2e, the total current is proportional to
`farCurrent = (ρp/mp)(np − Φ) − (ρe/me)(ne + Φ)`.

## How it follows from the hypothesis
1. `alpha_neg`: if β > 0 and the species is condensed (ρ = 0 is not a minimiser on ρ ≥ 0), then α < 0. If instead α ≥ 0, then f(σ) ≥ 0 = f(0) for every σ ≥ 0, which contradicts condensation.
2. `gl_min_exists`: if α < 0 and β > 0, then r = −α/β > 0 and f(σ) − f(r) = (β/2)(σ − r)² ≥ 0. So there is a strictly positive global minimiser. Applying this to both species at the hypothesised megabar liquid metallic state gives ρe, ρp > 0.
3. Set a = ρe/me > 0 and b = ρp/mp > 0. The proton stiffness b uses mp > me > 0. Write s = a + b > 0.
4. For windings (1, 0), the far-field current is −bΦ − a(1 + Φ). It vanishes if and only if Φ s = −a, that is, Φ = Φe = −a/s. For windings (0, 1), it is b(1 − Φ) − aΦ, which vanishes if and only if Φ = Φp = b/s. Both are proved with `eq_div_iff` and `linear_combination`.
5. Since 0 < a < s, we get −1 < Φe < 0. Since 0 < b < s, we get 0 < Φp < 1. A real number strictly between two consecutive integers is not an integer (`not_int_of_neg`, `not_int_of_pos`, by casting and `omega`).
6. Φp − Φe = (b + a)/s = 1.
7. `reverse`: a strictly positive GL minimiser forces condensation. If ρ = 0 were also a minimiser, then f(ρ) = 0, so α = −βρ/2, and then f(ρ/2) = −βρ²/8 < 0, a contradiction. So Result is equivalent to Hypothesis.

## Why the hypothesis is needed
Fractional flux needs both condensates at once. If either density were zero, the zero-current condition would reduce to a single species and force integer flux. Step 5 uses a > 0 and b > 0 strictly. The theorem `reverse` shows that Result implies the full hypothesis: a megabar metallic liquid with both electron and proton condensation. So Result cannot hold in any world where the hypothesis fails. `needs` gives an explicit world (hydrogen never liquid) where Result is false.

```lean
/-- Far-field supercurrent (up to a common positive factor) around a vortex with
    electron-pair phase winding `ne`, proton-pair phase winding `np`, enclosing
    flux `Φ` measured in units of the flux quantum h/2e. Electron pairs carry
    charge -2e, proton pairs +2e; each contributes its London stiffness ρ/m. -/
def farCurrent (me mp ρe ρp : ℝ) (ne np : ℤ) (Φ : ℝ) : ℝ :=
  ρp / mp * ((np : ℝ) - Φ) - ρe / me * ((ne : ℝ) + Φ)

def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    ∃ ρe ρp : ℝ, 0 < ρe ∧ 0 < ρp ∧
      (∀ σ : ℝ, 0 ≤ σ → glFree (w.αe P T) (w.βe P T) ρe ≤ glFree (w.αe P T) (w.βe P T) σ) ∧
      (∀ σ : ℝ, 0 ≤ σ → glFree (w.αp P T) (w.βp P T) ρp ≤ glFree (w.αp P T) (w.βp P T) σ) ∧
      ∃ Φe Φp : ℝ,
        (∀ Φ : ℝ, farCurrent w.me w.mp ρe ρp 1 0 Φ = 0 ↔ Φ = Φe) ∧
        (∀ Φ : ℝ, farCurrent w.me w.mp ρe ρp 0 1 Φ = 0 ↔ Φ = Φp) ∧
        (∀ k : ℤ, Φe ≠ k) ∧ (∀ k : ℤ, Φp ≠ k) ∧ Φp - Φe = 1
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The headline claim matches Result. Elementary (1,0) and (0,1) vortices have unique zero-current fluxes Φe = −a/(a+b) and Φp = b/(a+b), with a = ρe/me and b = ρp/mp. Neither is an integer, and Φp − Φe = 1. Some of the prose goes further than Result, which I discounted:
  - "Integer quantisation comes back only for the composite vortex" is not in Result. No composite vortex is stated, and nothing proves "only".
  - "Megabar liquid hydrogen has vortices" overstates things. Result does not say vortices exist or are stable. It only gives the flux at which a London far-field current expression vanishes.
- **FROM_WILD.**
  - The non-integer flux follows from plain algebra once both London stiffnesses are positive. For two positive numbers a and b, a/(a+b) is in (0,1) and the two fractions differ by 1.
  - That is a property of any two-component London/GL model with opposite-charge condensates of equal pair charge. It is a modelling consequence, not a fact about hydrogen.
  - The wild content of the hypothesis is that megabar hydrogen is a metallic liquid with both electron and proton pairing. Here it is just an existential that gets carried through: `isLiquid` and `isMetal` are free predicates passed along unused.
  - Its only real job is to supply α < 0 and hence ρ > 0 for each species, which is standard Ginzburg–Landau minimisation.
  - The `reverse` equivalence just restates the hypothesis inside Result. It makes the dependence look essential without adding physics.
  - Smaller point: `me < mp` is never needed for the conclusion.
- **NOVELTY.** This is textbook Babaev.
  - Babaev, PRL 89, 067001 (2002), "Vortices with fractional flux in two-gap superconductors…", gives exactly Φ_i = Φ0 (ρ_i/m_i)/Σ_j(ρ_j/m_j). For opposite charges, the electron and proton fractions are offset so that they differ by one quantum.
  - Babaev–Sudbø–Ashcroft (Nature 2004, cond-mat/0410408) apply this explicitly to liquid metallic hydrogen.
  - Babaev–Jäykkä–Speight (2009) and Silaev (2011) follow it up.
  - Search: "Babaev fractional flux vortices liquid metallic hydrogen electron proton condensate".
- **Verdict:** not worth keeping. It restates a known 2002–2004 result inside a toy GL/London model, and the hypothesis adds nothing beyond "both densities are positive".

Sources:
- [Vortices with fractional flux in two-gap superconductors (cond-mat/0111192)](https://arxiv.org/pdf/cond-mat/0111192)
- [A superconductor to superfluid phase transition in liquid metallic hydrogen (cond-mat/0410408)](https://arxiv.org/pdf/cond-mat/0410408)
- [Magnetic field delocalization and flux inversion in fractional vortices (0903.3339)](https://arxiv.org/pdf/0903.3339)
- [Silaev, partial vortex penetration in metallic hydrogen (1008.1194)](https://pdf.arxiv.org/pdf/1008.1194)
- [Fractional vortices – Wikipedia](https://www.wikipedia.org/wiki/Fractional_vortices)
