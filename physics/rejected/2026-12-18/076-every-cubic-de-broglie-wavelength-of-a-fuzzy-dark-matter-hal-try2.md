# Every cubic de Broglie wavelength of a fuzzy dark matter halo holds more than 10^81 particles

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [076-every-cubic-de-broglie-wavelength-of-a-fuzzy-dark-matter-hal-try2.lean](076-every-cubic-de-broglie-wavelength-of-a-fuzzy-dark-matter-hal-try2.lean)

## Result
Assume all of dark matter is the hypothesised ultralight boson. Take any region where the dark matter energy density is at least 1 eV/cm³ (10^6 eV/m³). That is about a thousandth of the cosmic mean dark matter density and roughly 10^8 times below the density near the Sun. In any such region, the mean number of particles in one cube whose side is the de Broglie wavelength is at least 10^81.

This means the halo sits deep in the classical-field regime. Each phase-space cell is occupied by about 10^81 quanta. A fermion can put at most (2s+1) particles in each cell, so a fermionic species could not reach this occupancy without an absurd spin. That is the quantitative reason the "galaxy-sized wave" has to be bosonic and behaves as one coherent classical wave rather than a gas of particles.

## How it follows from the hypothesis
1. The hypothesis gives `fraction = 1`, so the species' number density is n = ρ / (m c²) with the full density ρ (in eV/m³ divided by the mass in eV).
2. The hypothesis gives the upper end of the mass window, m ≤ 10^-20 eV. Together with ρ ≥ 10^6 eV/m³, this gives n ≥ 10^26 m^-3 (`h1`, via `le_div_iff₀` and linear arithmetic).
3. The hypothesis gives the lower end of the wavelength window, λ ≥ 0.1 kpc ≈ 3.09 × 10^18 m. Cubing is monotone on non-negatives, so λ³ ≥ (kpc/10)³ ≈ 2.94 × 10^55 m³ (`h2`, `pow_le_pow_left₀`).
4. Multiplying the two monotone bounds gives n λ³ ≥ 10^26 · (kpc/10)³ ≈ 2.9 × 10^81 ≥ 10^81 (`h3` and `mul_le_mul`).

The bound uses the two ends of the hypothesis's windows that the kinetic-energy bound did not: the heaviest allowed mass and the shortest allowed wavelength. It also uses the "all of dark matter" clause.

## Why the hypothesis is needed
Take an ordinary 1 eV particle that makes up all of the dark matter and moves at 100 km/s. Its de Broglie wavelength is a few millimetres, so a cube of that size at density 10^6 eV/m³ holds far less than one particle, nowhere near 10^81. The same bound also fails if the species makes up none of the dark matter. The huge occupancy exists only because the particle is ultralight and its wavelength is galactic.

```lean
/-- Mean number of particles of the species in one cubic de Broglie
    wavelength, when the total dark-matter energy density is `rhoEV`
    (in eV per cubic metre). -/
def particlesPerCell (w : World) (rhoEV : ℝ) : ℝ :=
  w.fraction * rhoEV / w.massEV * deBroglie w ^ 3

/-- Wherever the dark-matter density is at least 1 eV/cm³ (1e6 eV/m³),
    each cubic de Broglie wavelength holds at least 1e81 particles. -/
def Result (w : World) : Prop :=
  ∀ rhoEV : ℝ, 1e6 ≤ rhoEV → 1e81 ≤ particlesPerCell w rhoEV
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The Lean `Result` only says that n·λ³ ≥ 10^81 whenever ρ ≥ 10^6 eV/m³. The English adds several things Lean does not prove:
  - It says "more than 10^81"; Lean proves ≥.
  - It reads a cube of the de Broglie wavelength as a "phase-space cell". That is only roughly true, since the factors of 2π and the velocity spread are left out.
  - It says the halo is "deep in the classical-field regime".
  - It says fermions are ruled out, calling this "the quantitative reason the wave has to be bosonic". Nothing in `Result` involves spin or Pauli blocking, and `Even twiceSpin` is never used in the proof.
  
  These are interpretations added on top of the theorem, so the answer is NO.
- **FROM_WILD.** The proof is unit arithmetic on two numbers that the hypothesis simply states: m ≤ 10^-20 eV and λ ≥ 0.1 kpc. It multiplies ρ/m by λ³, both read straight off those windows, plus fraction = 1. The physical content of the hypothesis is never touched: being bosonic, the Schrödinger–Poisson dynamics, soliton cores, suppressed small halos. Any particle given those parameter values would pass the same check, whether it is a boson, a fermion, or classical. It is also odd that the kiloparsec wavelength is put in as an assumption rather than derived from the mass and velocity. So this is a numerical restatement of the parameter windows, not a consequence of "quantum mechanics rules at galactic sizes".
- **NOVELTY.** A huge occupation number per de Broglie volume is the textbook reason fuzzy dark matter can be treated as a classical field. Hui's 2021 review gives N_dB ∼ (34 eV/m)⁴ (250 km/s / v)³, and ties large occupancy to the boson requirement through Pauli exclusion and the Tremaine–Gunn bound. At m = 10^-20 eV and Milky Way density that formula gives about 10^86, so it already covers the 10^81 lower bound for the stated density floor, up to the trivial density rescaling. The same point is in Hui, Ostriker, Tremaine and Witten (2017). Search used: "fuzzy dark matter occupation number de Broglie volume huge classical field Hui Ostriker Tremaine Witten".
- **Verdict:** not worth keeping. It is an arithmetic special case of a well-known estimate, it does not depend on what makes the hypothesis wild, and the English overstates what was proved.

Sources:
- [Hui, Ostriker, Tremaine, Witten, arXiv:1610.08297](https://arxiv.org/abs/1610.08297v2) / [ar5iv](https://ar5iv.labs.arxiv.org/html/1610.08297)
- [Hui, "Wave Dark Matter" review, arXiv:2101.11735](https://arxiv.org/pdf/2101.11735.pdf)
- [arXiv:2004.01188 (Hui, Joyce, Landry, Li, vortices)](https://arxiv.org/pdf/2004.01188v2.pdf)
