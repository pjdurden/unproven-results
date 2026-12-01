# Kiloparsec fuzzy dark matter caps halo speeds at 1600 km/s and makes the wave pattern last at least 60,000 years

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [076-kiloparsec-fuzzy-dark-matter-caps-halo-speeds-at-1600-km-s-a-try3.lean](076-kiloparsec-fuzzy-dark-matter-caps-halo-speeds-at-1600-km-s-a-try3.lean)

## Result
Take any world where the hypothesis holds. Then two things are true:

1. **Speed cap.** The typical dark-matter speed in the halo is at most 1.6×10⁶ m/s (1600 km/s, about c/187). So the halo is non-relativistic.
2. **Coherence time.** The wave crossing time τ = λ/v is at least 1.9×10¹² s, which is about 60,000 years. τ is the time the interference pattern (the "granules") takes to rearrange, i.e. the coherence time of the local field.

Together these mean that a kiloparsec-wavelength dark-matter wave cannot be hot. Its density pattern is frozen on any human or instrumental timescale. Any detector, pulsar-timing array or astrometric survey would see one fixed coherent configuration, not an averaged ensemble.

The hypothesis says nothing about halo speeds or time scales. Both follow from how the de Broglie relation ties together the mass window and the wavelength window.

## How it follows from the hypothesis
1. From the hypothesis, keep the mass floor m ≥ 10⁻²² eV and the wavelength floor λ ≥ 0.1 kpc.
2. λ > 0, because λ ≥ kpc/10 > 0.
3. Clearing the denominator in the de Broglie definition gives the exact identity λ · (m · eV · v) = 2πħc², with m in eV. So the product λ·m·v is a fixed constant of nature.
4. Multiplying the two floors gives λ·m ≥ (kpc/10)·10⁻²².
5. Solving the identity for the speed gives v = 2πħc² / (λ·m·eV).
6. Using π ≤ 4, the constant satisfies 2πħc² ≤ 7.6×10⁻¹⁷ J·m.
7. **Speed cap.** Combine steps 4 to 6:
   - v ≤ 7.6×10⁻¹⁷ / ((kpc/10)·10⁻²²·eV) ≤ 1.6×10⁶ m/s.
8. **Coherence time.** λ/v ≥ 1.9×10¹² s is the same as 1.9×10¹²·2πħc² ≤ λ·(λ·m·eV).
   - The left side is at most 1.9×10¹² · 7.6×10⁻¹⁷ ≈ 1.44×10⁻⁴.
   - The right side is at least (kpc/10)²·10⁻²²·eV ≈ 1.53×10⁻⁴.
   - The wavelength floor counts twice here, once directly and once through λ·m. That is why the bound is quadratic in the kiloparsec scale.

## Why the hypothesis is needed
Take a 1 eV particle moving at 2×10⁸ m/s, about 2c/3. This is a legitimate World, and the speed cap fails for it. Its de Broglie wavelength is about 2 μm and its crossing time is about 10⁻¹⁴ s, so the coherence bound fails too.

Neither floor is enough alone:
- With only the mass floor, a fast enough particle makes λ arbitrarily small.
- With only the wavelength floor, a heavier particle allows a larger v.

The bounds come from using both floors together through the fixed product λ·m·v.

```lean
/-- Coherence (crossing) time of the dark-matter wave pattern: the time for
    particles at the halo speed to cross one de Broglie wavelength, in seconds. -/
def coherenceTime (w : World) : ℝ := deBroglie w / w.vHalo

/-- Halo speeds are at most 1600 km/s, and the wave pattern stays coherent
    for at least 1.9e12 s (about 60,000 years). -/
def Result (w : World) : Prop :=
  w.vHalo ≤ 1.6e6 ∧ 1.9e12 ≤ coherenceTime w
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** Result only says two things: `vHalo ≤ 1.6e6` and `coherenceTime ≥ 1.9e12` s. The numbers in the English are right (1.9e12 s is about 60,200 years). But the English then adds claims that Result does not contain:
- The halo "cannot be hot."
- The density pattern is "frozen on any human or instrumental timescale."
- "Any detector, pulsar-timing array or astrometric survey would see one fixed coherent configuration, not an averaged ensemble."

These are physical interpretations about what detectors would observe, and Lean does not check them. Calling λ/v "the coherence time of the local field" is also a modelling choice; the literature uses several definitions that differ by O(1) factors. So the English claims more than Result says.

**From the wild part.** No. The proof uses only two numeric floors from the hypothesis, m ≥ 1e-22 eV and λ ≥ 0.1 kpc, plus the definition λ = 2πħc²/(m·eV·v).
- **Speed cap:** v = h/(mλ) evaluated at the two floors. This is a unit conversion of the hypothesis window, not a consequence of anything quantum on galactic scales.
- **Coherence time:** λ/v = λ²·m·eV/(2πħc²), which is again just the floors substituted in.
- **Nothing else is used:** the boson condition, `fraction = 1`, and the 1e-20 eV upper limit play no part.

So Result is a reparametrised, weakened restatement of the hypothesis's own numbers. The fact that real halos are non-relativistic (about 100 km/s) comes from observation, not from this derivation. A cap of 1600 km/s tells us nothing new.

**Novelty.** The quantity τ = λ/v = h/(mv²) is the standard FDM coherence time, and the scale λ ≈ 1.2 kpc for 1e-22 eV at 100 km/s is a textbook number. The granule and coherence timescales, including their relevance to pulsar timing, are discussed throughout the literature (Hui et al. 2017; Khmelnitsky & Rubakov 2014; and the papers below). Search used: "fuzzy dark matter coherence time de Broglie wavelength divided by velocity granules timescale".

Verdict: not worth keeping. It is a trivial unit-conversion corollary of the hypothesis's numeric bounds, and the English oversells it.

Sources:
- [arXiv 2211.13602 (τc = h/(m v²))](https://web3.arxiv.org/pdf/2211.13602)
- [arXiv 1905.13650, Stochastic fluctuations of bosonic dark matter](https://arxiv.org/pdf/1905.13650)
- [arXiv 1809.07673, Relaxation in a Fuzzy Dark Matter Halo (λ ≈ 1.2 kpc)](https://arxiv.org/pdf/1809.07673)
- [arXiv 2609.21135, Granular Structure and Local de Broglie Wavelength](https://arxiv.org/pdf/2609.21135)
- [arXiv 2504.01937, Hot and Fuzzy Dark Matter (wave-crossing time)](https://arxiv.org/html/2504.01937v2)
- [arXiv 1610.08297, Hui et al. 2016](https://arxiv.org/abs/1610.08297)
