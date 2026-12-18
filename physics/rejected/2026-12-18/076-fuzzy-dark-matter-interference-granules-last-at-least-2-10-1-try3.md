# Fuzzy dark matter interference granules last at least 2×10^12 seconds (about 63,000 years)

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [076-fuzzy-dark-matter-interference-granules-last-at-least-2-10-1-try3.lean](076-fuzzy-dark-matter-interference-granules-last-at-least-2-10-1-try3.lean)

## Result
Define the coherence time of the halo wave as τ = λ_dB / v. This is the time a halo particle takes to cross one de Broglie wavelength. It is also the timescale on which the interference granules of a wave dark matter halo reshuffle. If dark matter is the fuzzy boson of the hypothesis, then τ ≥ 2×10^12 s, about 63,000 years. The bound holds for every halo velocity: v drops out completely.

## How it follows from the hypothesis
1. From the hypothesis, take the mass floor m ≥ 10^-22 eV and the wavelength floor λ ≥ 0.1 kpc. Positivity of m, v and eV comes from the World data.
2. The de Broglie relation gives the exact identity λ · (m·eV·v) = 2πħc².
3. Rewrite τ ≥ 2×10^12 as 2×10^12 · v ≤ λ and argue by contradiction. If λ < 2×10^12 v, multiply both sides by λ·m·eV > 0. The right side then becomes 2×10^12 · 2πħc² by step 2. This gives λ²·m·eV < 2×10^12 · 2πħc².
4. Both floors give λ²·m·eV ≥ (0.1 kpc)² · 10^-22 · eV ≈ 1.5255×10^-4 (SI units).
5. Using π ≤ 4, 2×10^12 · 2πħc² ≤ 1.5165×10^-4, which is smaller. This contradicts step 3.

The key point is that the hypothesis fixes the product λ·m·v. Pairing a lower bound on λ with a lower bound on m therefore removes the unknown halo velocity and leaves a bound on λ²m. That quantity is the crossing time.

## Why the hypothesis is needed
For an ordinary particle the crossing time is tiny. Take m = 1 eV moving at 100 km/s. Its de Broglie wavelength is a few millimetres and τ is about 10^-8 s, so Result fails. The bound only comes out because the hypothesis puts a light particle together with a wavelength of at least a tenth of a kiloparsec. A long-lived granular pattern needs exactly that wave picture of halos.

The proof uses only the mass and wavelength windows. It does not use the boson condition or fraction = 1.

```lean
/-- Coherence time of the halo wave, in seconds: the time a particle takes
    to cross one de Broglie wavelength. Interference granules in a wave
    dark-matter halo reshuffle on this timescale. -/
def coherenceTime (w : World) : ℝ := deBroglie w / w.vHalo

/-- The coherence time is at least 2e12 s (about 63,000 years),
    whatever the halo velocity. -/
def Result (w : World) : Prop := 2e12 ≤ coherenceTime w
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH (fails).** As a statement, the English matches the Result: 2×10¹² s is about 63,400 years, and v really does drop out. The interpretive claim overreaches. The Result only bounds τ = λ_dB/v, the time to cross one de Broglie wavelength. The English says "interference granules last at least 2×10¹² s", which is a physical claim about how long granules live. The literature's de Broglie time is usually ħ/(mσ²) or 2πħ/(mσ²), depending on convention, so "granule lifetime" depends on a convention and on order-unity factors. Calling the Lean definition the granule lifetime adds meaning the formal Result does not contain. Since unsure means NO, this is NO.
- **FROM_WILD (fails).** Substitute v = 2πħc²/(λ·m·eV) into λ/v and you get τ = λ²·m·eV/(2πħc²). The Result is just the lower corners of the two numerical windows in the hypothesis put into that formula: λ ≥ 0.1 kpc and m ≥ 10⁻²² eV. That is arithmetic on modelling bounds, not a consequence of the physics in the wild claim. The derivation itself admits it uses neither the boson condition nor fraction = 1. The "kpc scale = 0.1–10 kpc" window is a choice made by whoever wrote the Lean model, and the floor comes from that choice. The bound is also physically empty. It is set by a corner case (λ = 0.1 kpc with m = 10⁻²² eV, which forces v ≈ 1200 km/s). Realistic values (m = 10⁻²² eV, v ≈ 100 km/s, λ ≈ 1.2 kpc) give τ ≈ 4×10¹⁴ s, about 10 million years, so the claimed bound is about 200 times too loose to be informative. The "ordinary particle" contrast (1 eV) just restates that the hypothesis assumes a light particle.
- **NOVELTY: KNOWN.** The granule crossing (de Broglie) time τ = λ_dB/Δv = 2πħ/(mΔv²) is standard in fuzzy dark matter reviews and papers, including Hui et al. 2017 and later dynamical-heating and pulsar-timing work. Search: "fuzzy dark matter granule coherence time ħ/(mσ²) de Broglie crossing time".
- **Verdict: not worth keeping.** It is a numerical restatement of the hypothesis's windows plus a textbook timescale, giving a loose and decorative bound.

Sources:
- [Ultralight fuzzy dark matter review (arXiv:2507.00705)](https://arxiv.org/pdf/2507.00705)
- [Dark Matter Constraints from Small-Scale Cosmic Structure (arXiv:2607.28564)](https://arxiv.org/pdf/2607.28564)
- [Interference with Gravitational Instability: Hot and Fuzzy Dark Matter (arXiv:2504.01937)](https://arxiv.org/html/2504.01937v2)
- [Granular Structure and Local de Broglie Wavelength in FDM Halos (arXiv:2609.21135)](https://arxiv.org/pdf/2609.21135)
- [arXiv:2211.02565](https://pdf.arxiv.org/pdf/2211.02565)
