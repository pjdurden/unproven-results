# Fuzzy dark matter puts over 1e89 particles in each de Broglie volume near the Sun

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [076-fuzzy-dark-matter-puts-over-1e89-particles-in-each-de-brogli-try2.lean](076-fuzzy-dark-matter-puts-over-1e89-particles-in-each-de-brogli-try2.lean)

## Result

Take the standard local dark-matter density, 0.3 GeV/cm³ = 3e14 eV/m³ (this value is a fixed modelling input). If dark matter is the particle described by the hypothesis, its number density near the Sun is n = fraction · ρ / m. The number of particles in one cubic de Broglie wavelength, N = n λ³, is then at least 1e89.

Since λ = h/p, the quantity n λ³ equals the phase-space density times h³. That is the mean occupation number of a single quantum state, up to a factor of order one. So the result says each quantum state holds more than 1e89 quanta. Two things follow:
- The halo behaves as a classical wave field, not as a gas of separate particles.
- Fermions cannot fill this role. The Pauli principle allows at most 2s+1 quanta per state, so a fermion would need a spin of order 1e89. This is the Tremaine-Gunn argument pushed to an extreme. It is why the hypothesis's demand for a boson is self-consistent rather than an arbitrary label.

## How it follows from the hypothesis

1. From the hypothesis: fraction = 1, m ≤ 1e-20 eV, and λ ≥ kpc/10.
2. With fraction = 1 and m ≤ 1e-20 eV, the number density is n = 3e14 / m ≥ 3e34 per m³. Proof: divide, then a linear bound.
3. λ ≥ kpc/10 ≥ 0, and cubing preserves order, so λ³ ≥ (kpc/10)³ ≈ 2.94e55 m³.
4. Multiply the two non-negative lower bounds: N ≥ 3e34 · (kpc/10)³ ≈ 8.8e89 ≥ 1e89.

The light mass makes particles numerous. The galactic-scale wavelength makes the cell enormous. The fraction = 1 condition makes all of the local density count. All three parts of the hypothesis are needed.

## Why the hypothesis is needed

Consider a world with the same light boson but making up none of the dark matter (fraction = 0). The occupation is 0, so the Result fails. Heavier particles or shorter wavelengths also cut N by many orders of magnitude. For example, a 100 GeV WIMP has N far below 1, which means it behaves as particles. A huge occupation per quantum state only appears when the dark matter is ultralight, makes up all of the dark matter, and has a galaxy-sized wavelength.

```lean
/-- Local dark-matter density, 0.3 GeV / cm³, expressed in eV per m³. -/
def rhoLocalEV : ℝ := 3e14

/-- Mean number of particles of this species in one cubic de Broglie
    wavelength near the Sun: n λ³ with n = fraction · ρ_local / m.
    Since λ = h/p this is the phase-space occupation number per quantum
    state, up to an order-one factor. -/
def occupation (w : World) : ℝ :=
  w.fraction * rhoLocalEV / w.massEV * deBroglie w ^ 3

/-- More than 1e89 quanta per de Broglie volume: a classical wave field,
    far beyond any Pauli-limited (fermionic) occupation. -/
def Result (w : World) : Prop := 1e89 ≤ occupation w
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. MATCH: NO.** Result says only that `fraction · 3e14 / m · λ³ ≥ 1e89`. The English claims more than that:
- It says "each quantum state holds more than 1e89 quanta." Turning nλ³ into an occupation number per state is waved through as "up to an order-one factor." That factor is not formalized, and it is not harmless. With λ = h/p, the cell nλ³ is about (2π)³ ≈ 250 times bigger than the n·(ħ/p)³ count that conventions often use. The proved margin is 8.8e89 against 1e89, a factor of about 9, so the convention alone can wipe it out.
- The Pauli and Tremaine-Gunn conclusion ("a fermion would need spin ~1e89") is not in Result.
- The claim that the boson requirement is "self-consistent" is not in Result either.
- "Near the Sun" is just the hard-coded `rhoLocalEV`.

**2. FROM_WILD: NO.** This is arithmetic on bounds already written into the hypothesis. It multiplies (fixed ρ)/(m ≤ 1e-20) by (λ ≥ kpc/10)³. Nothing physical about "dark matter is a quantum wave" is used:
- The boson condition (`Even twiceSpin`) is never used.
- `deBroglie` and `vHalo` are never used either. The proof uses only the hypothesis's stated bound on λ.

The number also comes from the model, not the physics. Bosons with m ≈ 1e-20 eV can only have λ ≥ 0.1 kpc if v ≲ 12 km/s. That is far below the real halo speed near the Sun (~250 km/s). At real speeds, λ ≈ 1.2 kpc·(1e-22 eV/m)(100 km/s/v), and the occupation for m = 1e-20 is about 1e86, not ≥1e89. So the 1e89 floor comes from loosely combining the mass and wavelength ranges. The "all three parts needed" defense only shows that the inputs to the product matter. That is decorative use, not a consequence of the wild claim.

**3. NOVELTY: KNOWN.** The occupation number per de Broglie volume is a textbook calculation for ultralight dark matter. Hui's 2021 Annual Review gives N_dB ≈ (34 eV/m)⁴ (250 km/s / v)³ for the Milky Way. It concludes that for m ≪ 30 eV the occupation is huge and a classical wave description applies. The fermion and Pauli limit is the standard Tremaine-Gunn argument, which is also well known.

Searches: "fuzzy dark matter occupation number de Broglie volume huge classical wave Hui Ostriker Tremaine Witten".
- https://arxiv.org/pdf/1610.08297v1 (HOTW 2016, λ ~ kpc at 1e-22 eV)
- https://arxiv.org/pdf/2101.11735.pdf (Hui 2021 review, N_dB formula and classical-wave conclusion)
- https://arxiv.org/pdf/2004.01188v2.pdf (Hui et al. 2020, many particles per de Broglie volume means classical waves)

Verdict: not worth keeping. It is a known order-of-magnitude estimate, restated as arithmetic on modelling bounds, and the English oversells it.
