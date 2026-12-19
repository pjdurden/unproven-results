# Fuzzy dark matter's interference pattern lasts at least 2e12 seconds (more than 60,000 years)

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [076-fuzzy-dark-matter-s-interference-pattern-lasts-at-least-2e12-try3.lean](076-fuzzy-dark-matter-s-interference-pattern-lasts-at-least-2e12-try3.lean)

## Result
In any world where the hypothesis holds, the coherence time of the dark-matter wave in a galactic halo is at least 2 × 10¹² s, which is more than 60,000 years. The coherence time is t_c = λ_dB / v_halo: the time the halo's granular interference pattern takes to rearrange, and so the time over which the local field keeps its phase. Stated as a consequence, the density granules and the local field amplitude are effectively frozen over any human or instrument timescale. A detector or a star stays inside one coherent patch for tens of millennia, which is very different from the microsecond decorrelation that heavy particle dark matter has.

## How it follows from the hypothesis
1. The definition λ = 2πħc² / (m·eV·v) gives the exact identity λ · (m·eV·v) = 2πħc². So the de Broglie relation ties the halo speed to the wavelength and the mass.
2. Using that identity to remove v gives t_c = λ / v = λ² · m · eV / (2πħc²). Where λ is held fixed, the coherence time grows with λ squared and with the mass.
3. The hypothesis gives λ ≥ kpc/10, so λ·λ ≥ (kpc/10)². It also gives m ≥ 1e-22 eV. Together these give λ²·m·eV ≥ (kpc/10)²·1e-22·eV.
4. A numerical check with π ≤ 4 gives 2e12 · 2πħc² ≤ (kpc/10)²·1e-22·eV, which is about 1.517e-4 ≤ 1.525e-4.
5. Steps 1 to 4 give 2e12 · v · (λ m eV) ≤ λ · (λ m eV). Dividing by the positive quantity λ m eV gives 2e12 · v ≤ λ, which is t_c ≥ 2e12 s.

## Why the hypothesis is needed
Consider a particle of mass 1 eV moving at 100 km/s. It meets every sanity assumption of World. Its de Broglie wavelength is about 4 mm and its coherence time is about 4e-8 s, far below 2e12 s. The bound comes only from combining two parts of the wild claim: the ultralight mass and the kiloparsec-scale wavelength, which the de Broglie relation turns into a long coherence time.

```lean
/-- Coherence time of the dark-matter wave in a halo: the de Broglie
    wavelength divided by the halo speed (seconds). It is the time for
    the interference (granule) pattern to rearrange. -/
def coherenceTime (w : World) : ℝ := deBroglie w / w.vHalo

/-- The halo's wave pattern stays coherent for at least 2e12 s
    (more than 60,000 years). -/
def Result (w : World) : Prop := 2e12 ≤ coherenceTime w
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The headline claim, "in any world where the hypothesis holds, λ_dB / v_halo ≥ 2×10¹² s," says exactly what `Result` says. 2×10¹² s is about 63,000 years, so "more than 60,000 years" is right. The English adds some commentary that is not formalized: granules "frozen over any human timescale," a star staying "inside one coherent patch," and the comparison with "microsecond decorrelation" for heavy dark matter. These read as interpretation, not extra claims, so I am not counting them against the match. They should still be cut or marked as remarks.
- **From the wild part: this is a restatement.** The definition of `deBroglie` gives t_c = λ/v = λ²·m·eV/(2πħc²) as a pure algebraic identity. The proof then just inserts the hypothesis's two lower bounds, λ ≥ 0.1 kpc and m ≥ 1e-22 eV, and does arithmetic: t_min ≈ 2.56×10¹² s, rounded down to 2×10¹² using π ≤ 4. Nothing physical happens between the hypothesis and the result. It is the conjunct "λ ≥ kpc/10 with m ≥ 1e-22" converted into seconds. The boson-spin and fraction = 1 conjuncts are never used. The "why the hypothesis is needed" counterexample (a 1 eV particle) only shows the hypothesis isn't vacuous, not that the result depends on its physics in any real way.
- **The bound is also physically loose, close to meaningless.** The minimum sits at the corner λ = 0.1 kpc, m = 1e-22 eV, which forces v ≈ 1.2×10⁶ m/s (about 1200 km/s). That is not a realistic halo speed. For the canonical values (1e-22 eV, 100 km/s), t_c = h/(m v²) ≈ 4×10¹⁴ s, about 10⁷ years. The stated bound is two orders of magnitude weaker than the standard estimate. Separately, the hypothesis still uses the 1e-22 eV lower end, which the cited dwarf-galaxy constraint already excludes as all of dark matter.
- **Novelty.** The coherence time τ_c = h/(m v²) = λ_dB/v is the textbook estimate in the fuzzy dark matter and ultralight boson literature. It appears in Hui et al. 2017 and in later papers on stochastic fluctuations and halo relaxation, which give coherence times as a function of mass. The kpc / 10⁷-year scaling at 1e-22 eV is standard. The 2×10¹² s figure is just a weaker version of it.
- **Verdict:** not worth keeping. It is a unit conversion of the hypothesis's own bounds, it is a known result, and it is quantitatively weaker than the standard estimate.
- **Search:** "fuzzy dark matter coherence time de Broglie wavelength divided by velocity granules timescale years". Sources: [Stochastic fluctuations of bosonic dark matter (arXiv:1905.13650)](https://arxiv.org/pdf/1905.13650); [Relaxation in a Fuzzy Dark Matter Halo (arXiv:1809.07673)](https://arxiv.org/pdf/1809.07673); [Granular Structure and Local de Broglie Wavelength in FDM Halos (arXiv:2609.21135)](https://arxiv.org/pdf/2609.21135); [Fuzzy dark matter simulations (arXiv:2509.23231)](https://arxiv.org/pdf/2509.23231); [arXiv:2211.13602](https://web3.arxiv.org/pdf/2211.13602); Hui, Ostriker, Tremaine, Witten, [arXiv:1610.08297](https://arxiv.org/abs/1610.08297).
