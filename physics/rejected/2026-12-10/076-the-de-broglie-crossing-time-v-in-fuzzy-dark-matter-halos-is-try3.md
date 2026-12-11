# The de Broglie crossing time λ/v in fuzzy dark matter halos is at least 2×10^12 s

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [076-the-de-broglie-crossing-time-v-in-fuzzy-dark-matter-halos-is-try3.lean](076-the-de-broglie-crossing-time-v-in-fuzzy-dark-matter-halos-is-try3.lean)

## Result
Fix a world and its particle species. Take its de Broglie wavelength λ = 2πħ/(m v) at the halo speed v. The Result says that the time τ = λ/v a particle needs to cross one wavelength is at least 2×10^12 s, about 63,000 years. The model leaves the halo speed v free, and the bound holds for every v. This crossing time is the timescale on which the wave interference pattern of a halo changes.

## How it follows from the hypothesis
1. Multiply out the definition of λ. This gives the identity λ · (m·eV·v) = 2πħc².
2. The hypothesis gives m ≥ 10^-22 eV and λ ≥ kpc/10. Since λ > 0, it follows that λ²·m·eV ≥ (kpc/10)²·10^-22·eV.
3. Use π ≤ 4 to bound the other side: 2×10^12 · 2πħc² ≤ 2×10^12 · 8ħc².
4. Exact arithmetic with the SI constants gives 2×10^12 · 8ħc² ≤ (kpc/10)²·10^-22·eV. The two sides are about 1.5165×10^-4 and 1.5255×10^-4.
5. Chain steps 2 to 4 and rewrite with the identity from step 1. This gives (λ·m·eV)·(2×10^12·v) ≤ (λ·m·eV)·λ.
6. Cancel the positive factor λ·m·eV. This leaves 2×10^12·v ≤ λ, which is τ = λ/v ≥ 2×10^12 s.

The hypothesis does not fix v. The proof removes v by setting the lower mass bound against the lower wavelength bound, using τ = λ/v = m·eV·λ²/(2πħc²). A short crossing time would need a particle that is both light and has a short wavelength, and the hypothesis rules that out.

## Why the hypothesis is needed
Take an ordinary particle with m = 1 eV moving at v = 10^8 m/s. Then τ = 2πħc²/(m·eV·v²) is about 4×10^-2 s, so the Result fails. The long crossing time comes from two claims together: the particle is ultralight, and its wavelength reaches galactic size.

```lean
/-- Time for a halo particle to cross one de Broglie wavelength, λ / v, in seconds.
    It sets the timescale on which the wave interference pattern of the halo changes. -/
def coherenceTime (w : World) : ℝ :=
  deBroglie w / w.vHalo

/-- The de Broglie crossing time is at least 2e12 s (about 63,000 years). -/
def Result (w : World) : Prop :=
  2e12 ≤ coherenceTime w
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English says "τ = λ/v ≥ 2×10¹² s for every halo speed v", and that is exactly what `Result` states. "Timescale on which the interference pattern changes" is only an interpretive gloss, and the formal content does not go beyond it. My own check: at the extreme corner (m = 10⁻²² eV, λ = 0.1 kpc), τ = mλ²/h comes to about 2.56×10¹² s. So 2×10¹² s is a weakened form of the bound the hypothesis already implies.
- **FROM_WILD: NO.** τ = λ/v = m·λ²/(2πħ) is just a rearrangement of the de Broglie definition. The Result is the lower mass bound combined with the lower wavelength bound, both of which the hypothesis states numerically, put through that identity. So it is an arithmetic corollary of the hypothesis's own numerical bounds: a restatement plus a weaker constant. No physics is added. The wild part, that the particle is a boson and makes up all of dark matter (`Even twiceSpin`, `fraction = 1`), is never used. The Result would hold just the same for a fermion that is 1% of dark matter with the same m and λ. The "why the hypothesis is needed" example (a 1 eV particle) only shows that the numerical inputs matter. It does not show that the quantum-wave claim matters. The bound is also loose and adds nothing physically: about 6×10⁴ yr, against the canonical granule timescale of about 10⁷ yr (≈1 kpc / 100 km/s).
- **NOVELTY: KNOWN.** Hui et al. (2016/2017) and Hui's 2021 review describe interference granules of de Broglie size that fluctuate on the timescale λ/σ ~ ħ/(mσ²). That is standard fuzzy-dark-matter lore, and here it appears with a weaker constant. My search did not surface the explicit formula in snippets, but the papers below discuss granule coherence and crossing timescales.
- **Verdict:** not worth keeping. It is a decorative corollary of the hypothesis's numbers, and the result is already known.

Sources:
- [Hui, Ostriker, Tremaine, Witten ,  arXiv:1610.08297](https://arxiv.org/abs/1610.08297v2)
- [Hui ,  Wave Dark Matter review, arXiv:2101.11735](https://arxiv.org/pdf/2101.11735.pdf)
- [FDM as diffractive barrier ,  arXiv:2611.23580](https://arxiv.org/pdf/2611.23580)
- [Dark Matter Constraints from Small-Scale Cosmic Structure ,  arXiv:2607.28564](https://arxiv.org/pdf/2607.28564)
