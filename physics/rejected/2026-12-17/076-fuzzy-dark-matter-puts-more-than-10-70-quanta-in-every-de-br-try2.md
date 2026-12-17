# Fuzzy dark matter puts more than 10^70 quanta in every de Broglie cell

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [076-fuzzy-dark-matter-puts-more-than-10-70-quanta-in-every-de-br-try2.lean](076-fuzzy-dark-matter-puts-more-than-10-70-quanta-in-every-de-br-try2.lean)

## Result

Take a local dark-matter density of 0.3 GeV/cm³, which is 3·10¹⁴ eV/m³. If all of dark matter is a particle with mass at most 10⁻²⁰ eV, then the average number of these particles inside one cube of side equal to their de Broglie wavelength is more than 10⁷⁰.

This holds for any halo speed below c, so the chosen kpc wavelength window plays no part in the bound. At that occupation the dark matter behaves as a classical wave field. A fermion could hold at most one particle per state, so it could not do this.

## How it follows from the hypothesis

1. The number density is n = fraction · ρ / (m c²). The hypothesis sets fraction = 1, so n = 3·10¹⁴ / m (with m in eV).
2. By definition, λ · (m · eV · v) = 2πħc².
3. Because v < c, it follows that λ m · eV · c > 2πħc², so λ m > 2πħc/eV ≈ 1.24·10⁻⁶ m. The proof uses π > 3 to show λ m ≥ 10⁻⁶.
4. The hypothesis gives m ≤ 10⁻²⁰ eV, so λ ≥ 10⁻⁶/10⁻²⁰ = 10¹⁴ m, and therefore λ³ ≥ 10⁴².
5. The occupation is N = n λ³ = 3·10¹⁴ λ³ / m. Then N · m ≥ 3·10⁵⁶ ≥ 10⁷⁰ · 10⁻²⁰ ≥ 10⁷⁰ · m, so N ≥ 10⁷⁰.

## Why the hypothesis is needed

Two parts of the hypothesis carry the result. The first is the ultralight mass: N grows as 1/m⁴, so a heavy candidate such as a 100 GeV WIMP has N far below 1. The second is the claim that this species is all of dark matter. If the species makes up none of dark matter (fraction = 0), the occupation is 0. The theorem `needs` proves exactly this.

```lean
/-- Local dark-matter energy density, 0.3 GeV/cm³, expressed in eV per m³. -/
def rhoDM : ℝ := 3e14

/-- Number density of the species (per m³): fraction · ρ / (m c²). -/
def numberDensity (w : World) : ℝ := w.fraction * rhoDM / w.massEV

/-- Mean number of particles in one cube whose side is the de Broglie wavelength. -/
def cellOccupation (w : World) : ℝ := numberDensity w * deBroglie w ^ 3

/-- More than 10^70 dark-matter quanta share each de Broglie cell. -/
def Result (w : World) : Prop := 1e70 ≤ cellOccupation w
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English claims more than the Lean `Result` proves.
  - The title says "in **every** de Broglie cell." `Result` only bounds the *mean* occupation, computed at one fixed density (`rhoDM` = 0.3 GeV/cm³, the local value). It says nothing about each cell, or about halos or regions with other densities.
  - The English says "more than 10⁷⁰", but `Result` is `1e70 ≤ …`. This is minor.
  - "The dark matter behaves as a classical wave field" and "a fermion could not do this" are not in `Result`. The theorem also never uses `Even twiceSpin`, so bosonic statistics play no part. A spin-½ `World` with the same mass gives the same number. This means the "Pauli" framing is commentary, not something proved.
- **FROM_WILD:** The proof is unit arithmetic. It uses only these pieces:
  - the modelling assumption `vHalo < c`;
  - `fraction = 1`;
  - the upper bound `m ≤ 1e-20 eV`.
  
  The wild parts are not used: the bosonic nature, the kpc wavelength window, and the claim that quantum mechanics rules at galactic sizes. The English itself admits the kpc window "plays no part." The result amounts to "for any particle lighter than 1e-20 eV at the local density, n·λ³ is huge." That is a definitional special case of the de Broglie occupation formula N ~ ρ/m⁴v³, plugged in at a mass bound. The `needs` check (fraction = 0 gives 0) is trivial and decorative. The bound is also extremely loose: the realistic v ~ 250 km/s gives ~10⁹⁴ at 10⁻²² eV, not 10⁷⁰.
- **NOVELTY:** This is textbook material. Hui, Ostriker, Tremaine and Witten (2017) and Hui's 2021 review both derive the occupation per de Broglie volume. The review gives N_dB ~ (34 eV/m)⁴ (250 km/s / v)³ and states explicitly that for m ≲ 30 eV the occupancy is so large the dark matter is best described as a classical field. The 10⁷⁰ bound is a weakened, v→c version of that known estimate.
- **Search:** "fuzzy dark matter occupation number de Broglie volume 10^94 Hui Ostriker Tremaine Witten classical field". Sources:
  - [arXiv:1610.08297 (HOTW)](https://arxiv.org/abs/1610.08297)
  - [ar5iv HOTW](https://ar5iv.labs.arxiv.org/html/1610.08297)
  - [arXiv:2101.11735 (Hui review, gives the N_dB formula)](https://arxiv.org/pdf/2101.11735.pdf)
- **Verdict:** Not worth keeping.
