# Fuzzy dark matter granules last at least 79,000 years and the field keeps phase for more than 60,000 oscillations

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [076-fuzzy-dark-matter-granules-last-at-least-79-000-years-and-th-try3.lean](076-fuzzy-dark-matter-granules-last-at-least-79-000-years-and-th-try3.lean)

## Result
Take any world where the hypothesis holds: all dark matter is a boson of mass 1e-22 to 1e-20 eV, and its de Broglie wavelength in halos is 0.1 to 10 kpc. Two things then follow for the halo particles.

1. **Long-lived granules.** The coherence time τ = λ/v is at least 2.5e12 s, which is more than 79,000 years. This is the time the particles take to cross one de Broglie wavelength, so it sets how long the interference pattern in the halo survives.
2. **Slow particles.** The halo speed v is at most 1.21e6 m/s, so (c/v)² ≥ 6e4. Under the standard estimate, (c/v)² is the number of Compton oscillations the field completes within one coherence time, so the field acts like an oscillator with quality factor above 60,000.

The hypothesis never gives a bound on the speed directly. Speed enters only through λ, and both results come from removing it.

## How it follows from the hypothesis
1. Lemma `key`: λ · (m · eV · v) = 2πħc². This is just the definition of the de Broglie wavelength with the denominator cleared.
2. From the hypothesis we use m ≥ 1e-22 eV and λ ≥ kpc/10. Neither one bounds v by itself.
3. **Coherence time.** By step 1, v = 2πħc²/(λ m eV), so τ = λ/v = λ² m eV / (2πħc²). The time depends on λ squared times m, and the speed has dropped out. We bound λ² m from below with step 2 and π from above with π < 3.1416. That gives 2.5e12 · 2πħc² ≤ (kpc/10)² · 1e-22 · eV ≤ λ² m eV, which is τ ≥ 2.5e12 s (lemma `coh`).
4. **Speed.** Multiply v by λ m eV ≥ (kpc/10) · 1e-22 · eV. Step 1 and π < 3.1416 give v ≤ 1.21e6 m/s.
5. **Quality factor.** From step 4, 6e4 · v² ≤ 6e4 · (1.21e6)² ≤ c², so (c/v)² ≥ 6e4.

## Why the hypothesis is needed
In a world that ignores the hypothesis, such as particles of mass 1 eV moving at 1e8 m/s, (c/v)² = 9. That breaks the second part of the Result, which is the content of `needs`. The 79,000-year bound needs the ultralight mass and the kiloparsec wavelength together, because only the combination λ²m controls τ. An ordinary heavy particle at galactic speeds has a coherence time far below a second.

```lean
/-- Coherence time of the halo wave: time to cross one de Broglie wavelength (s). -/
def coherenceTime (w : World) : ℝ := deBroglie w / w.vHalo

/-- Halo granules persist at least 2.5e12 s (about 79,000 years), and
    (c/v)², the number of coherent field oscillations per coherence time, is at least 6e4. -/
def Result (w : World) : Prop :=
  (2.5e12 : ℝ) ≤ coherenceTime w ∧ (6e4 : ℝ) ≤ (cLight / w.vHalo) ^ 2
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The numbers check out. τ ≥ (kpc/10)²·1e-22 eV/(2πħc²) ≈ 2.56e12 s, which is about 81,000 yr, so "at least 79,000 years" holds. The speed bound is v ≤ 1.20e6 m/s, which gives (c/v)² ≥ 6.2e4. The English still says more than the Lean does, in three ways:
  - The Lean `Result` only gives (c/v)² ≥ 6e4. Saying "the field keeps phase for more than 60,000 oscillations" adds a physical reading (Compton oscillations per coherence time, quality factor) that the formal statement doesn't contain.
  - The Lean bound is ≥, not "more than".
  - "Granules persist" also reads physics into it. In the Lean, `coherenceTime` is just defined as λ/v. Nothing models granule lifetime or phase coherence.
- **FROM_WILD.** The proof uses only two stipulated numbers, m ≥ 1e-22 eV and λ ≥ 0.1 kpc, plus the definition λ = 2πħc²/(m·eV·v).
  - τ = λ²m·eV/(2πħc²) and v ≤ 2πħc²/(λ m eV) are algebra on that definition, evaluated at the endpoints of the ranges given as input.
  - The physically wild parts of the hypothesis (bosonic spin, fraction = 1, i.e. all of dark matter) are never used.
  - The "kiloparsec wavelength" is assumed, not derived. So the result just repackages the inputs: assume λ ~ kpc and m ~ 1e-22 eV, and τ = λ/v ~ 10⁵ yr follows from dimensional bookkeeping.
  - The conclusion v ≲ 1.2e6 m/s is simply "non-relativistic", which is already a premise of using the non-relativistic de Broglie formula.
  - This is a trivial instantiation of the definitions, not a consequence of the wild claim.
- **NOVELTY.** The granule crossing or coherence time τ = λ_dB/v = 2πħ/(mv²) is textbook fuzzy dark matter. It appears in Hui et al. 2017 (arXiv:1610.08297) and in reviews. Hui's review gives τ = λ_dB/Δv = 2πħ/(mΔv²), and others give τ_c ≈ 1/(mv₀²). The ratio ωτ = 2π(c/v)², the number of field oscillations per coherence time, is also standard in axion and ultralight dark matter direct-detection work, where it appears as the quality factor Q ~ (c/v)² ~ 10⁶ for v ~ 300 km/s. The numerical floors here, 2.5e12 s and 6e4, come from extreme corner values (λ = 0.1 kpc, v up to 1.2e6 m/s, far above real halo speeds), so they are weaker than the standard estimates.
- **Verdict.** Not worth keeping.

Sources:
- [Ultralight fuzzy dark matter review (arXiv:2507.00705)](https://arxiv.org/pdf/2507.00705)
- [Measuring the Quantum State of Dark Matter (arXiv:2211.13602)](https://arxiv.org/pdf/2211.13602)
- [Interference with Gravitational Instability: Hot and Fuzzy Dark Matter (arXiv:2504.01937)](https://arxiv.org/html/2504.01937v2)
- [Granular Structure and Local de Broglie Wavelength in FDM Halos (arXiv:2609.21135)](https://arxiv.org/pdf/2609.21135)
- [arXiv:2211.02565](https://pdf.arxiv.org/pdf/2211.02565)
