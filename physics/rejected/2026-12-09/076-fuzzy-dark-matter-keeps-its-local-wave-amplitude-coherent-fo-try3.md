# Fuzzy dark matter keeps its local wave amplitude coherent for at least 2×10^12 seconds (about 63,000 years)

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [076-fuzzy-dark-matter-keeps-its-local-wave-amplitude-coherent-fo-try3.lean](076-fuzzy-dark-matter-keeps-its-local-wave-amplitude-coherent-fo-try3.lean)

## Result

A wave dark-matter field has a random interference pattern ("granules"). At any fixed point that pattern changes on the coherence time, the time it takes the halo's velocity spread to move one de Broglie wavelength:

t_c = λ_dB / v.

The theorem says: if the hypothesis holds, then t_c ≥ 2×10^12 s, which is about 63,000 years. This holds for every halo speed the model allows.

The model does not fix v, and t_c could be made as short as you like by choosing v freely. The bound appears only after v is removed. Using the de Broglie relation, t_c = m λ² / (2πħ) in SI units. The mass floor of 10^-22 eV and the wavelength floor of 0.1 kpc then bound it from below. This is why any laboratory or pulsar-timing search running for years or decades sees one frozen random draw of the field amplitude. It never sees an average over many draws.

## How it follows from the hypothesis

1. From the definition of λ_dB we get the exact identity λ_dB · (m_eV · eV · v) = 2πħc² (lemma `deBroglie_mul`). It holds because m, eV and v are all positive.
2. The hypothesis gives m_eV ≥ 10^-22 and λ_dB ≥ kpc/10 > 0. Multiplying these monotone bounds gives m_eV · eV · λ_dB² ≥ 10^-22 · eV · (kpc/10)².
3. Using π ≤ 4, a numerical check shows 2×10^12 · 2πħc² ≤ 10^-22 · eV · (kpc/10)². The left side is at most about 1.5165×10^-4 and the right side is about 1.5255×10^-4 (lemma `numeric`).
4. To show 2×10^12 ≤ λ_dB / v, it is enough to show 2×10^12 v ≤ λ_dB. Suppose instead that λ_dB < 2×10^12 v. Multiply both sides by m_eV · eV · λ_dB > 0. Then step 1 gives m_eV · eV · λ_dB² < 2×10^12 · 2πħc², which contradicts steps 2 and 3.

## Why the hypothesis is needed

Take a 1 eV particle with halo speed 100 km/s, which is an ordinary warm or cold dark-matter candidate. Its de Broglie wavelength is about 4 mm, so t_c ≈ 4×10^-8 s, nowhere near 2×10^12 s. The bound depends on both parts of the wild claim working together: the ultralight mass and the kiloparsec wavelength. Neither one alone bounds t_c, because v is free.

```lean
/-- Coherence time of the wave dark-matter field at a fixed point:
    the time for the halo velocity spread to cross one de Broglie
    wavelength, t_c = λ / v, in seconds. -/
def coherenceTime (w : World) : ℝ := deBroglie w / w.vHalo

/-- The local field amplitude stays coherent for at least 2e12 s
    (about 63,000 years). -/
def Result (w : World) : Prop := 2e12 ≤ coherenceTime w
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The Lean `Result` says only that λ_dB / v_Halo ≥ 2×10¹² s. The English goes further in two ways. First, it calls λ/v "the coherence time of the local wave amplitude." That is physical meaning the formal model does not contain: there is no field, no velocity distribution and no granule statistics. `vHalo` is one typical speed, not a velocity spread, yet the English calls it "the halo's velocity spread." Second, it says lab and pulsar-timing searches "see one frozen random draw of the field amplitude." Nothing in Lean supports that. The number itself is right: mλ²/(2πħ) at m = 10⁻²² eV and λ = 0.1 kpc is about 2.56×10¹² s. But the claim says more than the theorem does, so MATCH is NO.
- **FROM_WILD.** Using λ = 2πħ/(mv), λ/v equals mλ²/(2πħ). The proof takes the two lower bounds written into the `Hypothesis` (m ≥ 10⁻²² eV and λ ≥ kpc/10) and multiplies them together. This is unit conversion on numbers that were put in by hand. The 0.1 kpc floor is the model's own definition of "kpc scale," and the 2×10¹² figure is just its lower corner. The physics content is not used: integer spin, `fraction = 1`, quantum behaviour at galactic scales, solitons. A Lean structure with any "mass ≥ a, wavelength ≥ b" constraint would give the same result. So this is a numerical restatement of the hypothesis's parameter box, which counts as NO. The argument in "why the hypothesis is needed" (a 1 eV particle) only shows that the numeric bounds are needed. It does not show that the wild physical claim is needed.
- **Physics quality.** The bound is very loose and the reference value is out of date. The hypothesis's own Status note says dwarf galaxies require m ≳ 2.2×10⁻²¹ eV, which excludes the 10⁻²² eV corner that the 2×10¹² s figure comes from. The usual estimate, τ_c ~ 2πħ/(mσ²), gives about 10⁵–10⁶ yr for 10⁻²² eV and σ ~ 100 km/s, well above 63,000 yr.
- **NOVELTY.** Both points are standard. The coherence time τ_c ~ ħ/(mσ²) is in Hui, Ostriker, Tremaine & Witten (2016) and the Hui 2021 ARAA review. The point that a stochastic amplitude matters when the observation time is shorter than τ_c is in Centers et al. (2019, "Stochastic fluctuations of bosonic dark matter") and in pulsar-timing papers. One search ("ultralight dark matter coherence time stochastic amplitude pulsar timing") found this treated routinely:
  - [Fermi-LAT PTA ULDM constraints](https://arxiv.org/pdf/2303.17545): measurement time much shorter than coherence time means the amplitude is drawn from a distribution
  - [ULDM statistics for pulsar timing detection](https://arxiv.org/html/2502.15874v2)
  - [EPTA conformal ULDM constraints](https://arxiv.org/html/2405.01633v2)
  - [Pulsar timing of ultralight vector DM](https://arxiv.org/pdf/2505.22719)
  - [Quadratically coupled ULDM](https://arxiv.org/html/2510.13945v1)
  - [arXiv 2411.18051](https://www.arxiv.org/pdf/2411.18051)
  - [PRL 10.1103/hgnx-w1dn](https://journals.aps.org/prl/pdf/10.1103/hgnx-w1dn)
- **Verdict.** Discard. It is a known order-of-magnitude estimate, reached by multiplying the bounds that define the hypothesis, at a mass the hypothesis's own Status note says is excluded.
