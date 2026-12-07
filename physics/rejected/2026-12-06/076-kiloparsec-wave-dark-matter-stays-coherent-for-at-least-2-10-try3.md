# Kiloparsec wave dark matter stays coherent for at least 2×10^12 s and at least 3×10^4 field oscillations

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [076-kiloparsec-wave-dark-matter-stays-coherent-for-at-least-2-10-try3.lean](076-kiloparsec-wave-dark-matter-stays-coherent-for-at-least-2-10-try3.lean)

## Result
In the time it takes a particle to cross one de Broglie wavelength, the field completes many oscillations. That crossing time is t_coh = λ/v. The field oscillates once per Compton period T = 2πħ/(mc²).

If the hypothesis holds, two things follow at any point of the halo:

1. t_coh ≥ 2×10^12 s, which is about 63,000 years.
2. t_coh ≥ 3×10^4 · T.

So halo dark matter acts as a nearly pure tone, with quality factor Q = t_coh/T ≥ 3×10^4. Because t_coh/T = c²/v², this also means the halo particles are non-relativistic, with v/c ≤ 1/173. This bound is not assumed. It follows from the hypothesis, which in turn justifies the non-relativistic de Broglie formula the hypothesis uses.

## How it follows from the hypothesis
1. Clear the denominator of the de Broglie formula: λ · (m·eV·v) = 2πħc². This holds because m, eV and v are positive.
2. The bound π ≤ 4 gives 2πħc² ≤ 8ħc².
3. **Coherence time.** Write t_coh = λ/v and multiply through by λ·m·eV. Then 2×10^12 · v ≤ λ is equivalent to 2×10^12 · (2πħc²) ≤ λ²·m·eV. The hypothesis gives λ ≥ kpc/10 and m ≥ 10^-22 eV, so λ²·m·eV ≥ (kpc/10)²·10^-22·eV. A numerical check shows this is at least 2×10^12 · 8ħc².
4. **Speed bound.** Combine λ ≥ kpc/10 and m ≥ 10^-22 eV with step 1: v · (kpc/10) · (10^-22·eV) ≤ λ·m·eV·v = 2πħc² ≤ 8ħc². Squaring and a numerical check give 3×10^4 · v² ≤ c².
5. **Quality factor.** Multiply λ/v ≥ 3×10^4 · 2πħ/(m·eV) through by m·eV·v². The factor m·eV cancels, and by step 1 the inequality becomes 2πħ · (3×10^4 · v²) ≤ 2πħc². That is step 4 multiplied by 2πħ > 0.

## Why the hypothesis is needed
Without the hypothesis, nothing ties the halo speed to anything except v < c. Take a particle of 10^-22 eV moving at 10^8 m/s. Its de Broglie wavelength is only about 10^-3 kpc. Its coherence time is below 5×10^8 s, so the first part of the Result fails. Lean proves this in `needs`.

The Result needs the mass bound and the kiloparsec wavelength together. The mass bound alone puts no limit on v. The wavelength range alone puts no limit on m.

```lean
/-- Coherence time of the field: time to cross one de Broglie wavelength (s). -/
def cohTime (w : World) : ℝ := deBroglie w / w.vHalo

/-- Compton oscillation period of the field, 2πħ / (m c²), in seconds. -/
def oscPeriod (w : World) : ℝ := 2 * Real.pi * hbar / (w.massEV * eV)

/-- The local dark-matter field is a long-lived, nearly monochromatic tone:
    coherent for at least 2×10^12 s, and for at least 3×10^4 oscillations. -/
def Result (w : World) : Prop :=
  (2e12 : ℝ) ≤ cohTime w ∧ (3e4 : ℝ) * oscPeriod w ≤ cohTime w
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English states the two Lean conjuncts: cohTime ≥ 2×10^12 s and cohTime ≥ 3×10^4 · oscPeriod. The other claims add nothing beyond `Result`:
  - "~63,000 yr" is the same as 2×10^12 s.
  - Q = t_coh/T equals c²/v² exactly by definition, so "v/c ≤ 1/173" is just the second conjunct rewritten (√(3×10^4) ≈ 173).
  - "Nearly pure tone" is interpretation, not a separate claim.
  - One small overreach: saying the result "justifies the non-relativistic de Broglie formula" is circular, because the bound comes from that same formula. I am not counting this as a mismatch. The `needs` theorem is cited but not shown.
- **FROM_WILD.** The result is unit conversion applied to the parameter ranges written into the hypothesis.
  - From the definitions, t_coh = λ/v = λ²m/h, and t_coh/T = c²/v².
  - The minimum is at λ = 0.1 kpc and m = 10^-22 eV, which gives t_coh ≈ 2.6×10^12 s. The same corner gives c/v ≥ 249, so Q ≥ 6×10^4, and the stated thresholds 2×10^12 and 3×10^4 sit below these values.
  - The physically wild parts of the hypothesis are not used: bosonic spin (`Even twiceSpin`), `fraction = 1`, and the claim that dark matter actually is this field. The proof only needs the numerical boxes for m and λ.
  - The "speed bound is not assumed" point is circular. Fixing λ at kpc scale while m ≈ 10^-22 eV already fixes v ≈ h/(mλ).
  - The thresholds are weak. Real halos have v ~ 10^-3 c, which gives Q ~ 10^6, far above 3×10^4. The result tells us nothing about galaxies that the numbers put into the hypothesis did not already contain.
- **NOVELTY.** The relations t_coh ~ 2π/(m v²) and Q = t_coh/T_osc ~ v^-2 ~ 10^6, independent of mass, are standard in ultralight-dark-matter detection papers and in the fuzzy-dark-matter literature, including Hui et al. 2016 and Hui's 2021 review "Wave Dark Matter". A January 2026 preprint argues the usual coherence-time picture is incomplete when some dark matter is bound locally. That does not make this result new.
- **Verdict:** not worth keeping. It is a known relation with numbers plugged in, and it does not use the wild part of the hypothesis.

Searches: "ultralight dark matter coherence time quality factor 1/v^2 10^6 fuzzy dark matter"
- [Ultralight DM detection with mechanical quantum sensors, arXiv:1908.04797](https://arxiv.org/pdf/1908.04797)
- [MOLeQuTE, arXiv:2512.00166](https://arxiv.org/pdf/2512.00166) (states T_coh/(2π/ω) = v^-2 ≈ 10^6 = Q, mass-independent)
- [Is the Conventional Picture of Coherence Time Complete?, arXiv:2601.00955](https://arxiv.org/html/2601.00955v1)
- [Dark Matter Interferometry, arXiv:2009.14201](https://arxiv.org/pdf/2009.14201)
- [Hui et al. 2016, arXiv:1610.08297](https://arxiv.org/abs/1610.08297)
