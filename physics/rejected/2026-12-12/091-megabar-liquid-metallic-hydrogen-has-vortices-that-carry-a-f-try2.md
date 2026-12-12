# Megabar liquid metallic hydrogen has vortices that carry a fraction of a flux quantum

- Hypothesis: #91 Metallic hydrogen is a superconducting superfluid ([file](../../hypotheses/091-metallic-hydrogen-is-a-superconducting-superfluid.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [091-megabar-liquid-metallic-hydrogen-has-vortices-that-carry-a-f-try2.lean](091-megabar-liquid-metallic-hydrogen-has-vortices-that-carry-a-f-try2.lean)

## Result
Take the setting of the hypothesis: hydrogen at a pressure of at least 1 Mbar and a positive temperature, a metallic liquid. At that state point, equilibrium condensate densities exist for both electrons and protons. For every such pair of equilibrium densities ρe and ρp, a vortex that winds only the electron condensate carries a fraction of the flux quantum, `Φ/Φ0 = (ρe/me)/(ρe/me + ρp/mp)`, and that fraction lies strictly between 0 and 1. Here an equilibrium density means a global minimiser of that species' Ginzburg–Landau energy on ρ ≥ 0.

In an ordinary one-component superconductor this fraction is exactly 1, so flux is quantised in whole units. In the coexisting electron–proton liquid, a vortex in just one of the two condensates carries fractional flux. That is a signature you can measure, and it needs both species condensed.

## How it follows from the hypothesis
1. Unpack the hypothesis. It gives a state point (P, T) with P ≥ 10¹¹ Pa, T > 0, liquid and metallic, where the electron GL energy and the proton GL energy each fail to be minimised at ρ = 0.
2. Lemma `glEq_exists`. For one species with β > 0, write α = β r. If r ≥ 0, then f(σ) = β r σ + (β/2)σ² ≥ 0 = f(0) for all σ ≥ 0, so the species would not be condensed. So r < 0. Then ρ = −r ≥ 0 is a global minimiser, because f(σ) − f(−r) = (β/2)(σ + r)² ≥ 0. Applying this to both species gives the existence clause.
3. Lemma `pos_of_eq`. If a species is condensed, every equilibrium density is strictly positive. If some minimiser had ρ = 0, then ρ = 0 would minimise f on ρ ≥ 0, which contradicts condensation.
4. Masses. me > 0 is given, and mp > me gives mp > 0. So both superfluid stiffnesses ρe/me and ρp/mp are strictly positive.
5. With a, b > 0, the fraction a/(a + b) is positive, and it is below 1 because a < a + b. This holds for every pair of equilibrium densities.

## Why the hypothesis is needed
Take a megabar metallic liquid where only the electrons condense: αe = −1 and αp = +1, with βe = βp = 1. Then ρe = 1 and ρp = 0 are equilibrium densities, and the electron vortex carries (1/1)/(1/1 + 0) = 1 full flux quantum. So the "strictly less than 1" part of Result fails at every state point. The fractional flux comes from the proton condensate coexisting with the electron condensate in the same gauge field, which is the wild part of the claim.

```lean
/-- `ρ` is an equilibrium condensate density: a global minimiser of the GL energy on `ρ ≥ 0`. -/
def IsGLEquilibrium (α β ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ∀ σ : ℝ, 0 ≤ σ → glFree α β ρ ≤ glFree α β σ

/-- Flux (in units of the flux quantum) carried by a vortex winding only the electron
    phase in the two-component London limit: `(ρe/me) / (ρe/me + ρp/mp)`. -/
def electronVortexFlux (ρe me ρp mp : ℝ) : ℝ :=
  (ρe / me) / (ρe / me + ρp / mp)

def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    (∃ ρe ρp : ℝ, IsGLEquilibrium (w.αe P T) (w.βe P T) ρe ∧
                  IsGLEquilibrium (w.αp P T) (w.βp P T) ρp) ∧
    ∀ ρe ρp : ℝ, IsGLEquilibrium (w.αe P T) (w.βe P T) ρe →
                 IsGLEquilibrium (w.αp P T) (w.βp P T) ρp →
      0 < electronVortexFlux ρe w.me ρp w.mp ∧ electronVortexFlux ρe w.me ρp w.mp < 1
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The body of the English text says the same thing as Result: at a megabar, T>0, liquid and metallic state point, equilibrium densities exist for both species, and for every pair of them `(ρe/me)/(ρe/me+ρp/mp)` lies strictly in (0,1). Two parts go a little further than Result but are commentary only. The title says vortices "exist" and carry fractional flux, while Result only bounds a function defined as `electronVortexFlux`; it never models a vortex or proves the flux formula. The line "a measurable signature" is also commentary. Calling that function the vortex flux is true by definition, not proved. I'm still answering YES, because the claim stated in the Result section matches the theorem.
- **From the wild part.** Once you strip the labels, the proof is: "condensed" in the hypothesis means ρ=0 is not the minimiser, so every minimiser has ρ>0. Then for any a, b > 0, a/(a+b) lies in (0,1).
  - `isLiquid`, `isMetal`, P ≥ 1e11 and T > 0 are passed straight from the hypothesis to the result untouched. They are decorative.
  - The GL step is textbook minimisation of a quadratic: ρ = −α/β.
  - The only real content is "both species have positive density". That is the hypothesis restated, plus trivial algebra.
  - The physics is supplied entirely by the definition chosen for `electronVortexFlux`, which is the known two-component London-limit result. It is not derived from anything.
  - The "why needed" counterexample only shows that the hypothesis is used, not that it is used non-trivially.
  - This is a restatement plus known mathematics, so the answer is NO.
- **Novelty.** Fractional flux vortices in two-component charged condensates come from Babaev, PRL 89, 067001 (2002). The specific application to the electron and proton condensates in liquid metallic hydrogen, including the fraction carried by electronic vortices, is in Babaev–Sudbø–Ashcroft (Nature 2004) and in the 2005 follow-up paper. Smiseth et al. 2005 is the likely author list, but I didn't check it. My search was "Babaev fractional flux vortices liquid metallic hydrogen electron proton condensate".
- **Verdict.** Not worth keeping.

Sources:
- [Babaev, Vortices with fractional flux in two-gap superconductors (cond-mat/0111192)](https://arxiv.org/pdf/cond-mat/0111192)
- [Babaev, Sudbø, Ashcroft, Superconductor to superfluid transition in LMH (cond-mat/0410408)](https://arxiv.org/pdf/cond-mat/0410408)
- [Observation of a metallic superfluid in a numerical experiment (cond-mat/0508286)](https://arxiv.org/pdf/cond-mat/0508286)
- [Flux delocalization/inversion in fractional vortices (0903.3339)](https://arxiv.org/pdf/0903.3339)
- [Stable fractional flux vortices in two-component superconductors (1008.1194)](https://arxiv.org/pdf/1008.1194)
- [Wikipedia: Fractional vortices](https://en.wikipedia.org/wiki/Fractional_vortices)
