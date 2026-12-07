# Fuzzy dark matter puts more than 10^89 particles in each de Broglie cell of the solar neighbourhood

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [076-fuzzy-dark-matter-puts-more-than-10-89-particles-in-each-de-try2.lean](076-fuzzy-dark-matter-puts-more-than-10-89-particles-in-each-de-try2.lean)

## Result

Take the local dark-matter density to be 0.3 GeV/cm³ (3·10^14 eV/m³). For any world that satisfies the hypothesis, the number of dark-matter particles in a cube whose side is one de Broglie wavelength is at least 10^89.

The cube has side λ = h/(m v), and the momentum spread is about m v. So the cube's phase-space volume is λ³ (m v)³ = h³, which is one quantum cell. The count n λ³ is therefore the occupation number per quantum state. Fermions with spin s can hold at most 2s+1 particles per cell. An occupation of 10^89 is only possible for bosons, and it is why fuzzy dark matter acts as a classical field rather than as separate particles.

The bound 10^89 depends on the density constant chosen here. A larger standard value, such as 0.4 GeV/cm³, only makes the bound stronger.

## How it follows from the hypothesis

1. The hypothesis says all of dark matter is this species (fraction = 1). So the particle number density is n = ρ_local / m, with ρ_local in eV/m³ and m in eV.
2. The hypothesis caps the mass at m ≤ 10^-20 eV. So n ≥ 3·10^14 / 10^-20 = 3·10^34 particles per m³.
3. The hypothesis puts the wavelength at λ ≥ 0.1 kpc ≈ 3.09·10^18 m. Because cubing is monotone on nonnegative numbers, λ³ ≥ (kpc/10)³ ≈ 2.94·10^55 m³.
4. Multiplying two nonnegative lower bounds gives n λ³ ≥ 3·10^34 · (kpc/10)³ ≈ 8.8·10^89, which is at least 10^89. The last step is exact rational arithmetic using the CODATA value of the kpc.

## Why the hypothesis is needed

The result does not hold in general. If the species is only a negligible part of dark matter (fraction 0 in the extreme case), the occupation is 0. A heavy particle with a short wavelength, such as a WIMP, also gives an occupation far below 1. What drives the bound is the hypothesis's core claim that all of dark matter is an ultralight particle with a wavelength on galactic scales. The `needs` world is the fraction 0 case.

```lean
/-- Local dark-matter density near the Sun, 0.3 GeV/cm³, written in eV per m³. -/
def rhoLocal : ℝ := 3e14

/-- Number of particles of this species in a cube one de Broglie wavelength on a side
    (equivalently, the occupation number per phase-space cell h³). -/
def occupancy (w : World) : ℝ :=
  w.fraction * rhoLocal / w.massEV * deBroglie w ^ 3

/-- Each de Broglie cell holds at least 10^89 dark-matter particles. -/
def Result (w : World) : Prop := 1e89 ≤ occupancy w
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **MATCH.** The core bound in the English ("at least 10^89") does match `Result`. Several things are wrong around it:
(a) The title says "more than 10^89", which is a strict inequality; `Result` says `1e89 ≤`.
(b) "In the solar neighbourhood" is not modelled. Only the density is local (`rhoLocal`). The wavelength uses `vHalo`, which can be anything from 0 to c, and the 0.1–10 kpc window comes from the hypothesis, not from the local velocity dispersion. If you plug in v ≈ 230 km/s, m ≤ 1e-20 eV gives λ ≈ 0.5 kpc, which sits inside the window, but `Result` never uses that.
(c) The English claims things `Result` does not contain: that the count equals the occupation number per h³ cell, that fermions are limited to 2s+1, that only bosons are possible, and that FDM behaves as a classical field. None of these is formalized. The phase-space reading also quietly treats the momentum spread as m·v_halo. Because the English claims more than `Result` says, MATCH is NO.

**FROM_WILD.** `Result` is just arithmetic on numbers the hypothesis already fixes. `Hypothesis` sets the inputs: fraction = 1, m ≤ 1e-20 eV and λ ≥ kpc/10. The proof plugs these in: n ≥ 3e14/1e-20 and λ³ ≥ (kpc/10)³, so nλ³ ≳ 8.8e89. Nothing physical about "quantum mechanics at galactic scales" is used. The kpc wavelength is assumed as an input rather than derived from the mass and velocity, and the boson parity (`Even twiceSpin`) is never used. So the hypothesis is only a source of numbers to substitute. The "needs" witness (fraction = 0) shows nothing more than that the density factor appears in the formula. This is a dimensional-analysis restatement of the hypothesis's parameter ranges.

**NOVELTY.** This is textbook material for FDM and ultralight dark matter. Hui's 2021 review (arXiv:2101.11735) gives the number of particles per de Broglie volume for a Milky Way-like environment, N_dB ~ (34 eV/m)^4 (250 km/s / v)^3. Over the mass range here that gives roughly 1e88–1e96, and the review uses it to argue for a classical wave description when m ≲ 30 eV. Hui, Ostriker, Tremaine and Witten (2017, arXiv:1610.08297) also cover the large occupation number and the classical-field treatment. Searched: "fuzzy dark matter occupation number de Broglie volume enormous classical field Hui Ostriker Tremaine Witten".

**Verdict:** don't keep it. It is a numeric restatement of the inputs with an overstated English gloss, and the result is already in the literature.

Sources:
- [Hui 2021, Wave Dark Matter (arXiv:2101.11735)](https://arxiv.org/pdf/2101.11735.pdf)
- [Hui, Ostriker, Tremaine, Witten, Ultralight scalars as cosmological dark matter (arXiv:1610.08297)](https://arxiv.org/abs/1610.08297v2)
- [ar5iv HTML of 1610.08297](https://ar5iv.labs.arxiv.org/html/1610.08297)
