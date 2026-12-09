# Fuzzy dark matter granules last more than 30,000 years

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [076-fuzzy-dark-matter-granules-last-more-than-30-000-years-try1.lean](076-fuzzy-dark-matter-granules-last-more-than-30-000-years-try1.lean)

## Result
In fuzzy dark matter, interference between the wave modes of the halo field breaks the halo into density granules about one de Broglie wavelength across. The pattern rearranges itself over the coherence time τ = λ_dB / v, which is how long a particle at the typical halo speed takes to cross one wavelength. **Result:** if the hypothesis holds, τ ≥ 10¹² s, which is more than 30,000 years. The bound holds for every halo speed, and the speed never has to be known. Over any human or observational timescale, the granular pattern is effectively frozen.

## How it follows from the hypothesis
1. Write λ = deBroglie w, m = massEV and A = 2πħc². The definition of λ gives the exact identity λ · (m · eV · v) = A.
2. The goal τ = λ/v ≥ 10¹² is the same as λ ≥ 10¹² v. Assume the opposite, λ < 10¹² v.
3. Multiply both sides by λ·m·eV > 0. This gives λ²·m·eV < 10¹² · v·λ·m·eV, and by step 1 the right side equals 10¹²·A. The unknown speed v has now dropped out.
4. The hypothesis gives λ ≥ kpc/10 and m ≥ 10⁻²² eV. So λ²·m·eV ≥ (kpc/10)² · 10⁻²² · eV, which is about 1.5·10⁻⁴ J·m².
5. Using π ≤ 4, 10¹²·A ≤ 8·10¹²·ħc², which is about 7.6·10⁻⁵ J·m². That is smaller than the lower bound in step 4, so the assumption in step 2 is contradicted.

## Why the hypothesis is needed
The bound comes from combining two parts of the hypothesis: the floor on the particle mass and the floor on the wavelength (λ at least 0.1 kpc). An ordinary heavy particle breaks it. For a 1 eV particle moving at 100 km/s, the wavelength is a few millimetres and the crossing time is about 4·10⁻⁸ s. `needs` proves this counterexample.

```lean
/-- Coherence time of the halo's interference granules: the time to cross
    one de Broglie wavelength at the typical halo speed, in seconds. -/
def coherenceTime (w : World) : ℝ := deBroglie w / w.vHalo

/-- Granules persist for at least 1e12 s (more than 30,000 years). -/
def Result (w : World) : Prop := 1e12 ≤ coherenceTime w
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim fits the Lean statement. Result says τ = λ_dB/v ≥ 10¹² s, and 10¹² s is about 31,700 years, so "more than 30,000 years" is correct. "Holds for every halo speed" is also right: under the hypothesis, τ = λ²·m·eV/(2πħc²), so v drops out. The line that the pattern is "effectively frozen over observational timescales" is commentary, not part of the formal claim, but it doesn't overstate anything.
- **FROM_WILD: NO.** The result is a kinematic restatement of the wavelength clause, not a consequence of fuzzy dark matter physics.
  - **The modelling assumptions already give most of the bound.** The hypothesis sets λ ≥ 0.1 kpc ≈ 3.1·10¹⁸ m. The structure already requires v < c, so τ = λ/v > λ/c ≈ 10¹⁰ s. That is within a factor of 100 of the result, with no mass or boson assumption at all. The mass floor adds only that factor of 100: the two bounds together force v ≲ 1.2·10⁶ m/s, which gives τ ≳ 2.5·10¹² s.
  - **The wild content isn't used.** Bosonic statistics, all of dark matter being this field, soliton cores, wave dynamics and interference itself play no role. "Granules" and "coherence time" are only labels on λ/v.
  - **The bound depends on an arbitrary choice.** "Kiloparsec scale" was formalised as 0.1–10 kpc. If the floor were 0.01 kpc, the bound would drop by a factor of 100.
  - **The counterexample proves little.** It uses a 1 eV particle, which simply breaks the wavelength clause. In effect it shows that the restatement depends on what it restates.
- **NOVELTY: KNOWN.** The FDM literature already has the granule timescale t ~ λ_dB/σ ~ 2πħ/(mσ²): Hui et al. 2017 and Hui's 2021 review, and the ultralight dark matter review arXiv:2507.00705 states τ = λ_db/Δv = 2πħ/(mΔv²) outright. For m ~ 10⁻²² eV and σ ~ 100–250 km/s these estimates come to millions of years. That is a sharper standard estimate than the weak lower bound of about 3·10⁴ years proved here. My search didn't surface any source that states the result as a novel claim.
- **Verdict:** Not worth keeping. The arithmetic is correct but the physics is trivial, and a known order-of-magnitude estimate already covers it with a tighter bound.

Searches: "fuzzy dark matter granules coherence time de Broglie wavelength / velocity timescale Hui Ostriker Tremaine Witten".

Sources:
- [Hui, Ostriker, Tremaine, Witten ,  Ultralight scalars as cosmological dark matter (arXiv:1610.08297)](https://arxiv.org/abs/1610.08297v2)
- [Hui 2021 review (arXiv:2101.11735)](https://arxiv.org/pdf/2101.11735.pdf)
- [Ultralight fuzzy dark matter review (arXiv:2507.00705)](https://arxiv.org/pdf/2507.00705)
- [Granular Structure and Local de Broglie Wavelength in FDM Halos (arXiv:2609.21135)](https://arxiv.org/pdf/2609.21135)
- [FDM as a diffractive barrier (arXiv:2611.23580)](https://arxiv.org/pdf/2611.23580)
