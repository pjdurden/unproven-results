# Fuzzy dark matter is a highly occupied classical wave, which Pauli exclusion would rule out for a fermion

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-11-26
- Status: REJECTED
- Lean: [076-fuzzy-dark-matter-is-a-highly-occupied-classical-wave-which-try2.lean](076-fuzzy-dark-matter-is-a-highly-occupied-classical-wave-which-try2.lean)

## Result
Take the local dark-matter density to be 0.1 GeV/cm³ (10^14 eV/m³). This is deliberately set below the measured local value of about 0.3 to 0.4 GeV/cm³. Under the hypothesis, a cube one de Broglie wavelength on each side contains at least 10^80 particles of the dark-matter species. It also satisfies the quantum-statistics requirement: whenever that count exceeds the number of spin states, twiceSpin + 1, the particle must be a boson. In other words, the halo field is a classical wave with enormous occupation. That would be impossible for a fermion, because Pauli exclusion allows at most 2s+1 fermions per phase-space cell.

## How it follows from the hypothesis
1. `fraction = 1` means the species' number density is n = 10^14 / m per m³, with m in eV. The upper mass bound m ≤ 1e-20 eV then gives n ≥ 10^34 m⁻³ (`occ_bound`, step `hn`).
2. The lower wavelength bound λ ≥ kpc/10 ≈ 3.086e18 m gives λ ≥ 3e18 m. So λ³ ≥ 2.7e55 m³ (`hl3`).
3. Multiplying the two: N = n·λ³ ≥ 10^34 · 2.7·10^55 > 10^80 (`occ_bound`).
4. Because the occupancy is far above twiceSpin + 1, statistics only allow it if the spin is an integer. The hypothesis supplies `Even twiceSpin`, which gives the second conjunct (`main`).

## Why the hypothesis is needed
- **The `fraction = 1` part.** If this species makes up none of the dark matter, the occupancy is 0 and Result fails (`needs`).
- **The boson part.** Take a fermion (spin 1/2) with mass 1e-22 eV that makes up all the dark matter, at halo speed 100 km/s. Its occupancy exceeds 10^80, which is far more than its 2 spin states. Pauli exclusion would forbid this, and Result fails (`fermion_fails`).
- **The mass and wavelength parts.** The ultralight mass bound and the kiloparsec wavelength are both needed to push the count to 10^80. A GeV-scale particle at the same density gives far less than one particle per de Broglie cell.

```lean
/-- Local dark-matter energy density, taken conservatively as 0.1 GeV/cm³,
    expressed in eV per cubic metre. -/
def rhoDM_eV : ℝ := 1e14

/-- Number density (per m³) of the species: its share of the dark-matter
    density divided by its rest energy. -/
def numberDensity (w : World) : ℝ :=
  w.fraction * rhoDM_eV / w.massEV

/-- Number of particles of the species in a cube one de Broglie
    wavelength on a side (phase-space occupancy). -/
def cellOccupancy (w : World) : ℝ :=
  numberDensity w * deBroglie w ^ 3

/-- The species is a highly occupied classical wave (at least 1e80 particles
    per de Broglie cell), and this is consistent with quantum statistics:
    occupancy above the number of spin states requires a boson. -/
def Result (w : World) : Prop :=
  1e80 ≤ cellOccupancy w ∧
  ((w.twiceSpin : ℝ) + 1 < cellOccupancy w → Even w.twiceSpin)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:**
  - The first part of Result is a pure arithmetic bound: n·λ³ ≥ 1e80. The English rewords this as "the halo field is a classical wave", which Result never formalizes.
  - The title says Pauli exclusion "would rule out" a fermion. That is overclaimed. The second part of Result is just "occupancy > twiceSpin+1 → Even twiceSpin", a statement put in by hand. It does not encode Pauli exclusion or any spin-statistics rule.
  - `fermion_fails` holds only because that implication is false when spin is odd. No physics shows a fermion is excluded.
  - So the English claims more than Result contains.
- **FROM_WILD:**
  - The second part is the hypothesis's own `Even twiceSpin` copied through an implication. It is decorative.
  - The first part only multiplies two bounds that the Hypothesis states directly: m ≤ 1e-20 eV (with fraction = 1, this gives n ≥ 1e34 m⁻³) and λ ≥ kpc/10 (so λ³ ≥ 2.7e55 m³). The answer then depends on the chosen density of 0.1 GeV/cm³, which is a modelling assumption.
  - No step uses the wild content: wave dynamics, soliton cores, or the suppression of small-scale structure. Anything with a light enough mass and a large enough λ passes in the same way. This is a special case of the textbook statement that occupancy per de Broglie volume scales as (34 eV/m)⁴ × (250 km/s / v)³.
- **NOVELTY:**
  - The claim is standard. The Hui reviews put the wave regime at m ≪ 30 eV, and the occupation in the fuzzy dark matter range is about 10^90 or more.
  - The Tremaine–Gunn / Pauli bound on fermionic dark matter is from 1979 and is well known.
  - Searched: "fuzzy dark matter occupation number de Broglie volume classical wave fermion Pauli Tremaine-Gunn".
  - Verdict: discard. The result is an arithmetic restatement of the hypothesis's bounds plus a tautology.

Sources:
- [arXiv:2101.11735 (Hui, "Wave Dark Matter" review)](https://arxiv.org/pdf/2101.11735.pdf)
- [arXiv:2404.05375 (FDM occupation number, classical field)](https://arxiv.org/pdf/2404.05375)
- [arXiv:2303.02169 (TASI lectures, Tremaine–Gunn fermion vs. boson bounds)](https://arxiv.org/pdf/2303.02169)
- [arXiv:1603.03797 (Lectures on Dark Matter Physics)](https://arxiv.org/pdf/1603.03797)
- [arXiv:2406.01705 (Dark Matter review, fuzzy dark matter at 1e-22 to 1e-20 eV)](https://arxiv.org/pdf/2406.01705)
