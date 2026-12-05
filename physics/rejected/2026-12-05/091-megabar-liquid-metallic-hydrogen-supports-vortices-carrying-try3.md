# Megabar liquid metallic hydrogen supports vortices carrying a strict fraction of a flux quantum

- Hypothesis: #91 Metallic hydrogen is a superconducting superfluid ([file](../../hypotheses/091-metallic-hydrogen-is-a-superconducting-superfluid.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [091-megabar-liquid-metallic-hydrogen-supports-vortices-carrying-try3.lean](091-megabar-liquid-metallic-hydrogen-supports-vortices-carrying-try3.lean)

## Result
Take a pressure of at least 1 Mbar and a positive temperature where hydrogen is a metallic liquid. Then:

1. **Unique ground state.** The equilibrium pair densities n_e = max(0, −α_e/β_e) and n_p = max(0, −α_p/β_p) are the unique minimisers of each condensate's Ginzburg–Landau free energy on ρ ≥ 0.
2. **Fractional flux.** A vortex that winds only the electron phase carries the flux Φ/Φ₀ = (n_e/m_e) / (n_e/m_e + n_p/m_p). This number lies strictly between 0 and 1.

A vortex that winds only the proton phase carries the rest, 1 − Φ/Φ₀. That is also strictly between 0 and 1. So the elementary vortices of this state carry a non-integer number of flux quanta. In an ordinary one-component superconductor, every vortex carries an integer number of flux quanta.

## How it follows from the hypothesis
1. `alpha_neg`: if β > 0 and a species is condensed in the GL sense, then α < 0. Otherwise α ρ + (β/2) ρ² ≥ 0 for every ρ ≥ 0, so ρ = 0 would be a minimiser.
2. `eqD_eq` and `eqD_pos`: if α < 0, the equilibrium density equals −α/β, and it is strictly positive.
3. `gl_sq`: if β x = −α, then f(σ) − f(x) = (β/2)(σ − x)².
4. `eq_min`: from step 3 with x = −α/β, every σ ≠ x has strictly higher free energy. So the equilibrium density is the unique minimiser.
5. The hypothesis gives one megabar, positive-temperature, liquid, metallic state where both species are condensed. Steps 1 and 2 then give n_e > 0 and n_p > 0. With m_e > 0 and m_p > m_e > 0, both a = n_e/m_e and b = n_p/m_p are positive. So 0 < a/(a+b) < 1.
6. Converse (`reverse`): suppose the flux fraction is strictly between 0 and 1. Then a > 0, since a = 0 gives a fraction of 0, and b > 0, since b = 0 gives a fraction of 1. So both equilibrium densities are positive, which forces α < 0 for each species. Step 3 then shows that ρ = 0 is not a minimiser, so both species are condensed.

## Why the hypothesis is needed
A strictly fractional flux needs **both** condensates to be present together. Take a world with α_e = −1, α_p = +1 and β = 1: the electrons condense and the protons do not. Then n_p = 0, and an electron vortex carries exactly 1 flux quantum (the fraction equals 1), so the Result fails. With only one condensate, every vortex carries an integer flux. The theorem `reverse` shows the link runs both ways: in this model, a strictly fractional flux at a megabar liquid metallic state is equivalent to the two-condensate hypothesis.

```lean
/-- Equilibrium pair density of a GL condensate: `max 0 (-α/β)`. -/
def eqDensity (α β : ℝ) : ℝ := max 0 (-α / β)

/-- Flux, in units of the flux quantum, of a vortex whose phase winding is in
    the electron condensate only, in the two-component London model with
    electron and proton condensates of pair densities `ne, np`:
    `(ne/me) / (ne/me + np/mp)`. -/
def fluxFraction (me mp ne np : ℝ) : ℝ := (ne / me) / (ne / me + np / mp)

/-- At megabar pressure and positive temperature, liquid metallic hydrogen has
    a unique GL ground state for each species, and its elementary
    electron-winding vortex carries a strictly fractional flux quantum. -/
def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    (∀ σ : ℝ, 0 ≤ σ → σ ≠ eqDensity (w.αe P T) (w.βe P T) →
      glFree (w.αe P T) (w.βe P T) (eqDensity (w.αe P T) (w.βe P T))
        < glFree (w.αe P T) (w.βe P T) σ) ∧
    (∀ σ : ℝ, 0 ≤ σ → σ ≠ eqDensity (w.αp P T) (w.βp P T) →
      glFree (w.αp P T) (w.βp P T) (eqDensity (w.αp P T) (w.βp P T))
        < glFree (w.αp P T) (w.βp P T) σ) ∧
    0 < fluxFraction w.me w.mp (eqDensity (w.αe P T) (w.βe P T))
          (eqDensity (w.αp P T) (w.βp P T)) ∧
    fluxFraction w.me w.mp (eqDensity (w.αe P T) (w.βe P T))
          (eqDensity (w.αp P T) (w.βp P T)) < 1
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** Points 1 and 2 of the English text match `Result`: each species has a unique Ginzburg–Landau minimiser, and the electron-winding flux fraction lies strictly between 0 and 1. The English then claims things `Result` does not contain. It says the proton-winding vortex carries 1 − Φ/Φ₀. It says every one-component vortex carries an integer number of flux quanta. It says `reverse` makes the two statements equivalent. None of these is in `Result`. Also, the flux formula (n_e/m_e)/(n_e/m_e + n_p/m_p) is not derived. It is put in as a definition (`fluxFraction`) and then described as physics the vortex "carries". `isLiquid` and `isMetal` are free predicates, so "metallic liquid" has no content in the model.
- **FROM_WILD:** The hypothesis is only used to get one point where both α values are negative. After that the argument is ordinary maths. With β > 0, completing the square shows −α/β is the unique minimiser. Then a, b > 0 gives 0 < a/(a+b) < 1. The physics is all in the modelling: the two-component London flux formula, which is put in by hand, and the Ginzburg–Landau form, which is assumed. The hypothesis itself only contributes two condensates with positive density. Any two-band superconductor gives the same result, so nothing depends on hydrogen, megabar pressure or the protons being liquid. The `reverse` direction only shows that `Result` restates the hypothesis inside this toy model.
- **NOVELTY:** Already known. Fractional-flux vortices in two-component superconductors, with liquid metallic hydrogen and deuterium named as the host, come from Babaev (PRL 2002, cond-mat/0111192). The same idea runs through Babaev–Sudbø–Ashcroft (Nature 2004, cond-mat/0410408) and later papers on stability and field delocalisation. The formula Φ/Φ₀ = (n_e/m_e)/Σ(n_i/m_i) is the standard result in those papers.
- **Verdict:** Not worth keeping. Whether metallic hydrogen really is a two-condensate liquid is the open question, and the formal proof never addresses it.
- **Searches:** One standard web search: "Babaev fractional flux vortices liquid metallic hydrogen two-component superconductor electron proton".
- **Sources:**
  - [Babaev, Vortices with fractional flux in two-gap superconductors and in extended Faddeev model (cond-mat/0111192)](https://arxiv.org/pdf/cond-mat/0111192)
  - [Babaev–Sudbø–Ashcroft (cond-mat/0410408)](https://pdf.arxiv.org/pdf/cond-mat/0410408)
  - [Stable fractional flux vortices and unconventional magnetic state in two-component superconductors (1008.1194)](https://arxiv.org/pdf/1008.1194)
  - [Magnetic field delocalization and flux inversion in fractional vortices in two-component superconductors (0903.3339)](https://arxiv.org/pdf/0903.3339)
  - [arXiv 1403.3373](https://www.arxiv.org/pdf/1403.3373)
  - [Nature Physics vol. 3 issue 8](https://www.nature.com/nphys/volumes/3/issues/8)
