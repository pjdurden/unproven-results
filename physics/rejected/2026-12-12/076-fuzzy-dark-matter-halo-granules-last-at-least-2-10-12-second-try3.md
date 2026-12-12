# Fuzzy dark matter halo granules last at least 2×10^12 seconds (about 63,000 years)

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [076-fuzzy-dark-matter-halo-granules-last-at-least-2-10-12-second-try3.lean](076-fuzzy-dark-matter-halo-granules-last-at-least-2-10-12-second-try3.lean)

## Result

The crossing time of one de Broglie wavelength, τ = λ_dB / v_halo, is at least 2×10^12 s. That is roughly 63,000 years.

In a wave dark matter halo, interference between the wave modes breaks the density into granules about λ_dB across. The pattern rearranges itself on the time τ, so τ is the coherence time of the granules. The result says that on any human or observational timescale, the granular structure of such a halo is frozen in place.

This holds for every halo speed v with 0 < v < c. No speed is put in by hand. The speed is fixed by the claimed mass window together with the claimed kpc wavelength.

## How it follows from the hypothesis

1. Turn the de Broglie relation around: λ · (m·eV·v) = 2πħc². Then v = 2πħc² / (m·eV·λ), so the halo speed is set by the mass and the wavelength together.
2. Put this into τ = λ/v to get τ = λ²·m·eV / (2πħc²). The claimed time is reached exactly when 2×10^12 · 2πħc² ≤ λ²·m·eV.
3. Use π ≤ 4 to get 2×10^12 · 2πħc² ≤ 2×10^12 · 8ħc² ≈ 1.516×10^-4 (SI units).
4. Take the lower ends of the two claimed windows, λ ≥ 0.1 kpc and m ≥ 10^-22 eV. Together they give (0.1 kpc)² · 10^-22 · eV ≈ 1.525×10^-4, which is larger than the number in step 3. Since λ and m are positive and λ² is monotone, λ²·m·eV ≥ (0.1 kpc)²·10^-22·eV.
5. Chain steps 3 and 4, then divide by λ·m·eV > 0. This gives 2×10^12·v ≤ λ, which means τ ≥ 2×10^12 s.

Both windows are needed. The mass window alone allows any speed up to c. The wavelength window alone, without the mass floor, allows arbitrarily short crossing times.

## Why the hypothesis is needed

Take a particle at the same 10^-22 eV but moving at 10^8 m/s. Its de Broglie wavelength is only about 4×10^16 m, and it crosses that in under a second, so the bound fails badly. Without the claim that the wavelength is kiloparsec-sized at these masses, nothing stops the granular structure from changing fast. The long-lived quantum granulation comes from the galaxy-sized wavelength.

```lean
/-- Coherence (granule-reshuffling) time of the halo wave pattern:
    the time to cross one de Broglie wavelength, in seconds. -/
def coherenceTime (w : World) : ℝ := deBroglie w / w.vHalo

/-- The halo's interference granules persist for at least 2e12 s
    (about 63,000 years). -/
def Result (w : World) : Prop := (2e12 : ℝ) ≤ coherenceTime w
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** Result is exactly τ = λ_dB / v ≥ 2×10¹² s, and the English headline says the same thing. The English goes a little further than the Lean. Calling τ the granule "lifetime" or "coherence time" and saying granules are "frozen on observational timescales" is interpretation, not something Lean proves. That framing is standard, though, so I don't count it against the match. One check: at the corner of the window (m = 10⁻²² eV, λ = 0.1 kpc) τ ≈ 2.56×10¹² s, about 81,000 yr, so the 2×10¹² s bound is correct but not tight.
- **FROM_WILD: NO.** Combine λ = 2πħ/(mv) with τ = λ/v and you get τ = mλ²/(2πħ), which is just the definitions rearranged. The Result then puts in the lower ends of the two windows the hypothesis assumes (m ≥ 10⁻²², λ ≥ 0.1 kpc) and compares two numbers.
  - None of the wild content is used. The parts that matter physically (that it is a boson, that it makes up all of dark matter, quantum effects at galactic scale, soliton cores) play no role in the proof.
  - The only physics left is the textbook de Broglie relation. If you set any massive particle's mass and wavelength to those values, you get the same bound.
  - "Both windows are needed" just means the bound depends on both numbers being stipulated. It doesn't make the hypothesis matter.
  - So the hypothesis is used only to supply parameter values, which counts as instantiation.
- **NOVELTY: KNOWN.** The granule crossing time τ ≈ λ_dB/v = 2πħ/(mv²) is a standard fuzzy-dark-matter scale. Hui et al. 2016 and later reviews give it, with the order of magnitude you'd expect. The 2×10¹² s figure is just that formula evaluated at the edge of the claimed parameter window.
- **Searches:** one search, "fuzzy dark matter granule coherence time de Broglie wavelength over velocity timescale". The FDM review (arXiv:2507.00705) gives τ = λ_db/Δv = 2πħ/(mΔv²) as the granule crossing time. Granule size and traversal time also appear in arXiv:2507.07963 and arXiv:2609.21135.
- **Verdict:** drop it.

Sources:
- [Ultralight fuzzy dark matter review (arXiv:2507.00705)](https://arxiv.org/pdf/2507.00705)
- [Granular Structure and Local de Broglie Wavelength in FDM Halos (arXiv:2609.21135)](https://arxiv.org/pdf/2609.21135)
- [Semi-Analytic model for FDM Granule Perturbations (arXiv:2507.07963)](https://arxiv.org/pdf/2507.07963)
- [Cosmological zoom-in simulation of FDM (arXiv:2504.10387)](https://arxiv.org/pdf/2504.10387)
- [Hui, Ostriker, Tremaine, Witten 2016 (arXiv:1610.08297)](https://arxiv.org/abs/1610.08297)
