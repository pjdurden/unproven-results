# Under the hypothesis, the local dark-matter field stays coherent for at least 10^12 seconds and at least 10^4 oscillation cycles

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-11-26
- Status: REJECTED
- Lean: [076-under-the-hypothesis-the-local-dark-matter-field-stays-coher-try3.lean](076-under-the-hypothesis-the-local-dark-matter-field-stays-coher-try3.lean)

## Result
Suppose the hypothesis holds. Then two things follow at any point inside a galactic halo.

1. The coherence time λ/v is at least 10^12 seconds, or about 32,000 years. This is the time the de Broglie interference pattern, the "granules", takes to drift past a fixed point.
2. The quality factor is at least 10^4. This is the coherence time divided by the Compton oscillation period 2πħ/(mc²) of the field. So the field goes through at least ten thousand oscillations at its rest-mass frequency before its amplitude and phase change.

For any experiment that runs on human timescales, the dark matter looks like one steady, almost perfectly monochromatic sinusoid. A particle-like dark matter of ordinary mass and speed fails both bounds badly. For example, a 1 eV particle moving at 10^8 m/s has a coherence time near 10^-14 s.

## How it follows from the hypothesis
1. **Mass from the claim.** The hypothesis gives m ≥ 1e-22 eV, so m > 0.
2. **Wavelength from the claim.** It also gives λ ≥ kpc/10, so λ > 0.
3. **Key identity.** The definition of the wavelength gives λ · (m·eV·v) = 2πħc². This ties the speed v to m and λ.
4. **Speed bound.** Combine steps 1 and 2: λ·m ≥ (kpc/10)·1e-22. Put that into step 3 and use π ≤ 4. The halo speed must satisfy v ≤ 2×10^6 m/s. The claim forces the halo to be non-relativistic, which is not an assumption of the model.
5. **Coherence time.** Multiply the target inequality 10^12·v ≤ λ by λ·m·eV. The left side becomes 10^12·2πħc² by step 3. The right side is λ²·m·eV ≥ (kpc/10)²·1e-22·eV ≈ 1.5×10^-4. The left side is at most about 7.6×10^-5, so the bound holds.
6. **Quality factor.** Clear the two divisions and use step 3. The ratio of coherence time to oscillation period comes out as exactly c²/v². With v ≤ 2×10^6 m/s from step 4, (10^4)·v² ≤ 4×10^16 ≤ c², so the quality factor is at least 10^4.

## Why the hypothesis is needed
Both bounds need the two wild ingredients together: an ultralight mass and a kiloparsec wavelength. The mass range alone cannot cap the speed, and the wavelength range alone cannot either. Only their product does, through λ·m·v = 2πħc²/eV.

Without the hypothesis, the bounds fail. Take a 1 eV particle at 10^8 m/s. It is a legal World, its de Broglie wavelength is about 4 μm, and its coherence time is about 4×10^-14 s, far below 10^12 s. The `needs` theorem proves exactly this.

```lean
/-- Coherence time of the field at a point: time for the de Broglie
    interference pattern to move past it, λ / v (seconds). -/
def coherenceTime (w : World) : ℝ := deBroglie w / w.vHalo

/-- Compton oscillation period of the field, 2πħ / (m c²) (seconds). -/
def oscPeriod (w : World) : ℝ := 2 * Real.pi * hbar / (w.massEV * eV)

/-- Number of field oscillations within one coherence time. -/
def qualityFactor (w : World) : ℝ := coherenceTime w / oscPeriod w

/-- The local dark-matter field is coherent for at least 1e12 s and for at
    least 1e4 oscillation cycles. -/
def Result (w : World) : Prop :=
  1e12 ≤ coherenceTime w ∧ 1e4 ≤ qualityFactor w
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** The English statement mostly matches Result: coherence time λ/v ≥ 1e12 s and quality factor ≥ 1e4. A few extra phrases go beyond what Lean proves: "at any point inside a galactic halo", "before its amplitude and phase change", and the human-timescale sinusoid remark. These are interpretation, not formal claims, so I accept the match, but only just. The `needs` theorem cited as the counterexample does not appear in the text I was given.

**From the wild part: NO.** Result is just the definitions with the hypothesis's numbers plugged in. It does not rest on the physically wild content.
- **Q is a known identity.** By definition, Q = coherenceTime/oscPeriod = (λ/v)·(mc²/2πħ) = c²/v². This is the standard result that a virialized field has Q ~ (c/v)². It holds for any particle mass. Q ≥ 1e4 only says v ≤ c/100. The proof gets that speed cap from the hypothesis through λ·m·v = 2πħc²/eV. But that is just the de Broglie definition run backwards. The hypothesis does not predict halo speeds; v ~ 1e5 m/s is an observed input.
- **The coherence time is a substitution.** λ/v ≥ 1e12 s comes from λ ≥ 0.1 kpc ≈ 3e18 m and v ≤ 2e6 m/s. That is plugging the hypothesis's numbers into the definition.
- **Most of the hypothesis is unused.** "Boson" (even spin) and "fraction = 1", which make up most of the physical claim, play no role. Neither does the upper mass bound or the upper wavelength bound.
- **The "why the hypothesis is needed" argument is weak.** It only shows that other parameter values give other numbers. That is instantiation, not a consequence that rests on the wild part.
- **Physically it gets things backwards.** In the real argument, a non-relativistic halo is the observed starting point and the kpc wavelength follows from it. Deriving the non-relativistic speed from an assumed kpc wavelength is circular as physics.

**Novelty: KNOWN.** Coherence time τ ~ λ_dB/v ~ (m v²)⁻¹ and Q ~ (c/v)² ~ 10⁶ are textbook results in wave/axion dark matter. They appear in Hui et al. 2016 and in Hui's 2021 review "Wave Dark Matter". The stochastic-fluctuations paper below states τ_c = (f_c v²/c²)⁻¹ with quality factor ~10⁶. A formal treatment of coherence time exists in the Cheong–Rodd–Wang paper. For m ~ 1e-22 eV, the coherence time of ~1e5–1e6 yr (≈ 1e13 s) is a standard estimate. Searched: "fuzzy dark matter coherence time de Broglie wavelength / velocity quality factor (c/v)^2 10^6".

**Verdict:** not worth keeping. It is a restatement of standard kinematics with the hypothesis's numbers inserted.

Sources:
- [Stochastic fluctuations of bosonic dark matter (arXiv:1905.13650)](https://arxiv.org/pdf/1905.13650)
- [Cheong, Rodd, Wang, quantum description of wave dark matter (arXiv:2408.04696)](https://export.arxiv.org/pdf/2408.04696)
- [PhysRevD.111.015028](https://knowledge.uchicago.edu/record/14459/files/PhysRevD.111.015028.pdf)
- [Coherent and incoherent structures in fuzzy dark matter halos (arXiv:2211.02565)](https://arxiv.org/pdf/2211.02565)
- [Hui, Ostriker, Tremaine, Witten (arXiv:1610.08297)](https://arxiv.org/abs/1610.08297)
