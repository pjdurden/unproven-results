# Fuzzy dark matter waves stay coherent for at least 2×10^12 seconds

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [076-fuzzy-dark-matter-waves-stay-coherent-for-at-least-2-10-12-s-try3.lean](076-fuzzy-dark-matter-waves-stay-coherent-for-at-least-2-10-12-s-try3.lean)

## Result
Define the coherence time of the halo wave as τ = λ / v_halo. This is the time the halo particles take to cross one de Broglie wavelength. It is also the time over which the random interference pattern (the "granules") at a fixed point reshuffles. If the hypothesis holds, then τ ≥ 2×10^12 s, which is about 63,000 years. This holds for any halo speed allowed by the hypothesis. Over any human experiment, the local dark-matter field therefore has a fixed amplitude and phase pattern. It does not average over its stochastic fluctuations.

## How it follows from the hypothesis
1. The definition of λ gives λ · (m·eV·v) = 2πħc² exactly.
2. τ = λ/v, so 2×10^12 ≤ τ is equivalent to 2×10^12 · v ≤ λ. Multiply both sides by the positive quantity m·eV·λ. By step 1 the left side becomes 2×10^12 · 2πħc², so the speed v drops out. The condition becomes 2×10^12 · 2πħc² ≤ λ · (m·eV·λ). Physically, τ = m λ² / (2πħ) in mass units.
3. Use π ≤ 4 to bound the left side above by 2×10^12 · 8ħc², which is about 1.517×10^-4.
4. The hypothesis gives m ≥ 10^-22 eV and λ ≥ 0.1 kpc. So the right side is at least (0.1 kpc)² · 10^-22 · eV, which is about 1.526×10^-4. That exceeds the bound from step 3, which closes the chain.

The argument needs two parts of the wild claim at once: the ultralight mass and the kiloparsec wavelength. The halo speed is not given and gets eliminated along the way.

## Why the hypothesis is needed
Take an ordinary 1 eV particle moving at 100 km/s. Its de Broglie wavelength is about 4×10^-15 m, so its coherence time is about 4×10^-20 s, far below the bound. Coherence over geological times is a feature of the galactic-scale quantum wave, not of dark matter in general.

```lean
/-- Coherence time of the dark-matter wave: time to cross one de Broglie
    wavelength at the halo speed (seconds). -/
def coherenceTime (w : World) : ℝ := deBroglie w / w.vHalo

/-- The local dark-matter wave stays coherent for at least 2e12 s (about 63,000 years). -/
def Result (w : World) : Prop := 2e12 ≤ coherenceTime w
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The headline matches Result exactly: τ = λ/v_halo ≥ 2×10¹² s, and 2×10¹² s is about 63,000 years. The English goes further than that, though. It says the local field "has a fixed amplitude and phase pattern over any human experiment" and "does not average over its stochastic fluctuations." It also equates λ/v with the time over which the granules reshuffle. None of that is in the Lean statement, which only defines a ratio and bounds it. Under the "no more" standard, that fails. The arithmetic checks out: 2×10¹²·8ħc² ≈ 1.517×10⁻⁴ and (0.1 kpc)²·10⁻²²·eV ≈ 1.526×10⁻⁴. With π instead of 4, the true minimum is about 2.56×10¹² s, so the stated bound is close to that minimum.
- **FROM_WILD.** Result is pure algebra on two conjuncts that the hypothesis states directly. Substituting v = 2πħc²/(mλ) gives τ = mλ²/(2πħ), so the lower bounds m ≥ 10⁻²² eV and λ ≥ 0.1 kpc give the bound straight away. That is a restatement of hypothesis bounds as a different combination of the same quantities, not a physical consequence. The wild content, a kpc-scale quantum wave, is assumed outright in the λ conjunct. Spin (Even twiceSpin) and fraction = 1 play no part. The 2×10¹² s figure is just the corner of the allowed parameter box (lowest m, shortest λ, which forces the highest v ≈ 1.5×10⁶ m/s). It isn't a typical halo value. The "why the hypothesis is needed" contrast with a 1 eV particle only shows that the bound fails outside the box that was assumed, which is circular. One more problem: the standard field coherence time is about ħ/(m v²), which is π times λ/v with λ = 2πħ/(mv). So even the definition used here is a loose proxy.
- **NOVELTY.** The scalings are textbook. In the ultralight dark matter literature, coherence length is about 1/(m v) and coherence time about 1/(m v²). For m around 10⁻²² eV at about 100 km/s, that comes out at millions of years, far longer than any experiment. Papers say directly that coherence can only be measured within an O(1)-year campaign for m ≳ 10⁻¹⁷ eV, so "coherent over human timescales" is already well known. Hui et al. 2016 (arXiv:1610.08297) and the follow-up granule and fluctuation literature use these timescales routinely.
- **Verdict:** not worth keeping. The result is a weaker, re-parameterised restatement of the hypothesis's own bounds, and the physical claim is standard.

Sources:
- [Measuring the Quantum State of Dark Matter (arXiv:2211.13602)](https://arxiv.org/pdf/2211.13602)
- [arXiv:2411.18051](https://www.arxiv.org/pdf/2411.18051)
- [arXiv:2408.04696](https://export.arxiv.org/pdf/2408.04696)
- [arXiv:2211.02565](https://pdf.arxiv.org/pdf/2211.02565)
- [Dark Matter Constraints from Small-Scale Cosmic Structure (arXiv:2607.28564)](https://arxiv.org/pdf/2607.28564)
- [arXiv:2203.05750](https://www.arxiv.org/pdf/2203.05750)
- [PhysRevD.111.015028](https://knowledge.uchicago.edu/record/14459/files/PhysRevD.111.015028.pdf)
- [arXiv:2507.07963](https://arxiv.org/pdf/2507.07963v3)
- [Fuzzy Dark Matter as a diffractive barrier (arXiv:2611.23580)](https://arxiv.org/pdf/2611.23580)
