# Fuzzy dark matter puts more than 10^88 particles in each de Broglie volume

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [076-fuzzy-dark-matter-puts-more-than-10-88-particles-in-each-de-try2.lean](076-fuzzy-dark-matter-puts-more-than-10-88-particles-in-each-de-try2.lean)

## Result
Take any galactic region where the total dark matter density is at least 1e-22 kg/m³. That is about 0.0015 solar masses per cubic parsec, far below the dark matter density near the Sun. In such a region, one de Broglie cube λ³ holds at least 10^88 dark matter particles.

This occupation number is why the hypothesis amounts to "quantum mechanics at galactic scales":
- So many particles share each quantum state that the dark matter acts as one classical wave field, not as a gas of separate particles.
- Fermions are ruled out. Pauli exclusion limits how many fermions can occupy a phase-space cell to the number of spin states, so a fermion would need more than 10^88 spin states.

The bound holds for every mass and halo speed the hypothesis allows.

## How it follows from the hypothesis
1. The occupancy is N = (f ρ / m) λ³. Here f is the species fraction, m = m_eV · eV / c² is the particle mass in kg, and λ is the de Broglie wavelength. Written out, N = f ρ λ³ c² / (m_eV · eV).
2. The hypothesis says all of dark matter is this species, so f = 1.
3. The wavelength clause gives λ ≥ kpc/10 > 0, so λ³ ≥ (kpc/10)³ ≈ 2.94e55 m³.
4. The mass clause gives m_eV ≤ 1e-20, so m_eV · eV ≤ 1e-20 · eV.
5. Clear the denominator and chain the bounds. What remains is 1e88 · 1e-20 · eV ≈ 1.6e49 ≤ 1e-22 · (kpc/10)³ · c² ≈ 2.6e50, which is true. So N ≥ 1.6e89 > 1e88 for every ρ ≥ 1e-22 kg/m³.

## Why the hypothesis is needed
Three parts of the claim are each essential:
- Without f = 1, a minor species with f → 0 has occupancy going to 0.
- Without the ultralight mass ceiling, the occupancy collapses as m⁻⁴.
- Without the galactic-scale wavelength, the occupancy collapses as λ³.

The theorem `needs` uses an ordinary 1 GeV particle (a standard WIMP-like candidate) that makes up all of dark matter and moves at 200 km/s. Its de Broglie wavelength is below 1e-11 m. At ρ = 1e-22 kg/m³ its occupancy is below 1e-28, so that dark matter behaves as particles, not as a wave.

```lean
/-- Mean number of dark-matter particles of this species inside one
    de Broglie cube λ³, in a region of total dark-matter mass density
    ρ (kg/m³): N = (fraction · ρ / m) · λ³ with m = massEV · eV / c². -/
def occupancy (w : World) (ρ : ℝ) : ℝ :=
  w.fraction * ρ * deBroglie w ^ 3 * cLight ^ 2 / (w.massEV * eV)

/-- In any region with dark-matter density at least 1e-22 kg/m³, each
    de Broglie volume holds at least 1e88 particles. -/
def Result (w : World) : Prop :=
  ∀ ρ : ℝ, 1e-22 ≤ ρ → 1e88 ≤ occupancy w ρ
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English says more than the Lean Result does.
  - The headline says "more than 10^88", but Result only proves `1e88 ≤ occupancy`. The derivation does reach about 1.6e89, but that bound is not what the theorem states.
  - "Fermions are ruled out" and "acts as one classical wave field" are physical interpretations that appear nowhere in Result. The fermion point is also circular, because the Hypothesis already assumes `Even twiceSpin` (a boson).
  - The text relies on a theorem `needs` that is not part of the submitted Result.
  - On the other side, ρ ≥ 1e-22 kg/m³ ≈ 0.0015 M☉/pc³ is correct, and the arithmetic is right: λ³ ≥ 2.94e55 m³ and N ≥ 1.65e89.
- **FROM_WILD:** Result is unit arithmetic on the parameter ranges the Hypothesis sets: f = 1, m ≤ 1e-20 eV and λ ≥ 0.1 kpc. Occupancy is just ρλ³/m, so putting a light mass and a large wavelength into ρλ³/m gives a huge number. That is a direct consequence of how the hypothesis is set up, not something learned from it. The modelling choices do all the work:
  - The ρ floor is chosen by hand.
  - The occupancy definition is plain counting.
  - The two inputs are not independent. Together with λ = 2πħ/(mv), the mass ceiling and the wavelength floor amount to a cap on v, which the model already allows.
  - Nothing about the physical content (soliton cores, suppressed small halos, or quantum behaviour at galactic scales) is used. It is a special case of the textbook formula N ~ ρλ³/m.
- **NOVELTY:** This is the standard calculation from the source literature. Hui's 2021 review (arXiv:2101.11735, eq. 2) gives N_dB ~ (34 eV/m)^4 (250 km/s / v)^3 for Milky-Way conditions. For m ≪ 30 eV it notes that occupancy is so large the particles act as a classical wave. That is exactly this Result's claim and its interpretation. At m = 1e-22 eV the formula gives about 10^94. Hui, Ostriker, Tremaine and Witten 2016 (arXiv:1610.08297) uses the same reasoning. The fermion exclusion is the well-known Tremaine–Gunn style argument.
- **Searches:** "fuzzy dark matter occupation number de Broglie volume Hui Ostriker Tremaine Witten".
- **Verdict:** Don't keep it. It restates a known textbook estimate, and the English claims more than the theorem proves.

Sources:
- [Hui 2021 review, arXiv:2101.11735](https://arxiv.org/pdf/2101.11735.pdf)
- [Hui, Ostriker, Tremaine, Witten 2016, arXiv:1610.08297](https://arxiv.org/abs/1610.08297v2)
- [ar5iv HTML version of 1610.08297](https://ar5iv.labs.arxiv.org/html/1610.08297)
