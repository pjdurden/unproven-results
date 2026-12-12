# Fuzzy dark matter puts more than 10^80 particles in each de Broglie cell at the Sun's dark matter density

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [076-fuzzy-dark-matter-puts-more-than-10-80-particles-in-each-de-try2.lean](076-fuzzy-dark-matter-puts-more-than-10-80-particles-in-each-de-try2.lean)

## Result
Take the standard local dark matter density, ρ = 0.4 GeV/cm³ = 4×10^14 eV/m³. Count the particles of the species inside one reduced de Broglie cube, of side λ/(2π). That count is the phase-space occupation number:

N = fraction · (ρ / m) · (λ / 2π)³.

The Result says N ≥ 10^80. With the exact value of π, the worst case allowed by the hypothesis gives about 5×10^87.

This means the halo cannot be pictured as a gas of separate particles. It is a classical wave field with an enormous occupation number. No fermion could do this, because the Pauli principle caps the occupation per state at 2s+1. The hypothesis requires a boson, and that is what makes such an occupation possible at all.

## How it follows from the hypothesis
1. The hypothesis says all of dark matter is this species (fraction = 1). This reduces N to (ρ/m)·(λ/2π)³.
2. The mass is at most 10^-20 eV. So the number density is ρ/m ≥ 4×10^14 / 10^-20 = 4×10^34 per m³.
3. The de Broglie wavelength is at least kpc/10. Using π ≤ 4, this gives λ/(2π) ≥ (kpc/10)/8 ≥ 3×10^17 m.
4. Cubing that bound gives (λ/2π)³ ≥ 2.7×10^52 m³.
5. Multiplying the bounds from steps 2 and 4 gives N ≥ 4×10^34 · 2.7×10^52 ≈ 1.08×10^87, which is at least 10^80.

## Why the hypothesis is needed
The wavelength and mass bounds alone are not enough. If the species makes up none of the dark matter (fraction = 0), N = 0 and the Result fails. This holds even for a boson with the same mass and speed. The occupation is huge only because of three parts of the claim together: this single species is all of dark matter (fraction = 1), its mass is ultralight, and its wavelength is kiloparsec-scale.

```lean
/-- Local dark-matter density near the Sun: 0.4 GeV/cm³ = 4e14 eV/m³
    (mass-energy density divided by eV). -/
def rhoLocal : ℝ := 4e14

/-- Phase-space occupation number: number of particles of this species
    in one reduced de Broglie cube (λ / 2π)³ at the local density. -/
def occupancy (w : World) : ℝ :=
  w.fraction * (rhoLocal / w.massEV) * (deBroglie w / (2 * Real.pi)) ^ 3

/-- The halo is a macroscopically occupied classical wave field:
    more than 10^80 particles per de Broglie cell. -/
def Result (w : World) : Prop :=
  (1e80 : ℝ) ≤ occupancy w
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The core number agrees. Result says occupancy ≥ 10^80, and the English says "more than 10^80", a small mismatch between ≥ and >. The English also claims more than Result contains. It says the hypothesis "requires a boson, and that is what makes such an occupation possible", and that no fermion could do this. Result never mentions spin. The `Even twiceSpin` part of the hypothesis is never used, and nothing about Pauli exclusion or occupation per state is formalised. So the claim about bosons is commentary the Lean statement does not back. The "worst case ≈5×10^87" figure is extra numerical commentary on top of that.
- **FROM_WILD:** Result is arithmetic on parameter bounds: N = fraction·(ρ/m)·(λ/2π)³. It plugs in m ≤ 1e-20 eV, λ ≥ 0.1 kpc and fraction = 1. The bounds on mass and wavelength are stated in the hypothesis itself. Spin is never used. The wild physics, that quantum wave behaviour governs galaxies and halos have soliton cores, plays no part. The "Why the hypothesis is needed" section only shows that setting fraction = 0 makes N = 0, which is a modelling knob, not physics. Result is a numerical restatement of "ultralight with kpc wavelength", so the hypothesis is used only through its numbers.
- **NOVELTY:** A huge occupation number per de Broglie volume is the textbook reason fuzzy dark matter is treated as a classical wave. The Hui et al. review gives the estimate N ~ (34 eV/m)^4 (250 km/s / v)^3, which is about 10^90 or more at these masses. The 2016 paper states the kpc-wavelength setup this rests on.
- **Searches:** one standard web search: "fuzzy dark matter occupation number de Broglie volume 10^94 Hui Ostriker Tremaine Witten". It did not confirm the exact 10^94 figure, but it did return the occupation-number scaling formula from the review. Sources: [arXiv:1610.08297](https://arxiv.org/pdf/1610.08297), [ar5iv 1610.08297](https://ar5iv.arxiv.org/html/1610.08297), [arXiv:2101.11735 (Hui review)](https://arxiv.org/pdf/2101.11735.pdf), [arXiv:2004.01188](https://arxiv.org/pdf/2004.01188v2.pdf).
- **Verdict:** Not worth keeping. It is a known, trivial consequence of the parameter values, and the English oversells it with a claim about bosons that the Lean statement does not contain.
