# Fuzzy dark matter puts more than 10^90 particles in each de Broglie volume near the Sun

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [076-fuzzy-dark-matter-puts-more-than-10-90-particles-in-each-de-try2.lean](076-fuzzy-dark-matter-puts-more-than-10-90-particles-in-each-de-try2.lean)

## Result
Suppose the dark-matter density is at least the solar-neighbourhood value of 0.4 GeV/cm³ (4·10^14 eV/m³). Then the number of dark-matter particles in one cubic de Broglie wavelength is at least 10^90. This occupation number is allowed by quantum statistics: either the species is a boson, or the number does not exceed the Pauli limit of 2s+1 per cell. At these occupations the halo acts as a classical wave field, not as a gas of particles.

## How it follows from the hypothesis
1. The hypothesis fixes `fraction = 1`, so all of the local density ρ is made of this species. The occupation number is then N = (ρ / m) · λ³, where ρ/m is the number density, since ρ is in eV/m³ and m is in eV.
2. Every density ρ in question satisfies ρ ≥ ρ_⊙ = 4·10^14 eV/m³. The mass bound m ≤ 10^-20 eV then gives a number density ρ/m ≥ 4·10^34 per m³.
3. The wavelength bound λ ≥ kpc/10 is a bound on a positive number, so λ³ ≥ (kpc/10)³ ≈ 2.94·10^55 m³.
4. Multiplying the two monotone bounds gives N ≥ 4·10^34 · (kpc/10)³ ≈ 1.18·10^90 ≥ 10^90.
5. The hypothesis says the twice-spin is even, so the species is a boson and the Pauli constraint holds trivially. A fermion of this mass could not have occupation 10^90, because each cell holds at most 2s+1 particles.

## Why the hypothesis is needed
The bound uses three things the hypothesis supplies: all of the dark matter is this one species, the mass is ultralight, and the wavelength is at least kiloparsec scale. Remove any one and it fails. If the species is only a negligible fraction (fraction = 0), the occupation is 0 (`needs`). A heavy particle has a tiny λ and a tiny occupation. A fermion with the same numbers breaks the statistics clause.

```lean
/-- Solar-neighbourhood dark-matter energy density, 0.4 GeV/cm³, in eV per m³. -/
def rhoSun : ℝ := 4e14

/-- Mean number of particles of the species in one cubic de Broglie wavelength,
    for a total dark-matter density ρ given in eV per m³. -/
def occupation (w : World) (ρ : ℝ) : ℝ :=
  w.fraction * (ρ / w.massEV) * deBroglie w ^ 3

/-- Wherever the dark-matter density is at least the local value, each de Broglie
    volume holds at least 10^90 particles, and this is allowed by quantum statistics
    (boson, or within the Pauli limit 2s+1 per cell). -/
def Result (w : World) : Prop :=
  ∀ ρ : ℝ, rhoSun ≤ ρ →
    1e90 ≤ occupation w ρ ∧
    (Even w.twiceSpin ∨ occupation w ρ ≤ (w.twiceSpin : ℝ) + 1)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English text says more than `Result` does. "At these occupations the halo acts as a classical wave field, not as a gas of particles" is a physical interpretation that `Result` never states. Nothing in `Result` mentions wave behaviour; it only gives a number bound plus a statistics disjunction. The title also says "more than 10^90", but `Result` says ≥ 10^90. The note about a fermion "of this mass" never being able to reach 10^90 is commentary and is not part of `Result` either. The rule is "exactly, no more", so this fails.
- **FROM_WILD:** `Result` is arithmetic on bounds written straight into `Hypothesis`: N = ρ/m · λ³ ≥ (4·10^14 / 10^-20) · (kpc/10)³ ≈ 1.2·10^90. The wild physics plays no part. The kpc-scale wavelength is simply assumed as a hypothesis clause, with v_halo left free, so it is never derived. The only role of "fraction = 1" is to make a multiplier equal 1. The statistics clause is trivial: `Even twiceSpin` appears in the hypothesis and is copied out again as the first disjunct. Swap in any species with m ≤ 10^-20 eV and λ ≥ 0.1 kpc and the result still holds, whatever the fuzzy dark matter (FDM) physics. Soliton cores, the suppression of small-scale structure and the quantum-pressure dynamics are never used. This is a direct instance of the assumptions (unit bookkeeping), not a consequence of "quantum mechanics rules at galactic sizes". It is also lopsided: the paper keeps only the worst case (m at the top of the range, λ at the bottom), so the 10^90 figure is a weak, conservative bound.
- **NOVELTY:** This is a textbook fact in the FDM literature. Hui's review *Wave Dark Matter* gives the occupation number per de Broglie volume as N_dB ∼ (34 eV/m)^4 (250 km/s / v)^3. That is about 10^94 at 10^-22 eV, which is far larger than 10^90. The review also says that for m ≪ 30 eV the particles are best described by classical waves. Hui, Ostriker, Tremaine and Witten (2016) make the same classical-field argument. The paper's version is a looser bound on a known result.
- **Verdict:** Not worth keeping. It is a restated assumption plus arithmetic, the English overclaims, and the result is already known in stronger form.
- **Search:** "fuzzy dark matter occupation number de Broglie volume 10^96 classical field Hui Ostriker Tremaine Witten"

Sources:
- [Hui, Ostriker, Tremaine, Witten ,  Ultralight scalars as cosmological dark matter (arXiv:1610.08297)](https://arxiv.org/abs/1610.08297)
- [Hui ,  Wave Dark Matter (arXiv:2101.11735)](https://arxiv.org/pdf/2101.11735.pdf)
