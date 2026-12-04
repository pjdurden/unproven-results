# Fuzzy dark matter oscillates at least 30,000 times per coherence time, and its coherence time is at least 1.5e12 seconds

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [076-fuzzy-dark-matter-oscillates-at-least-30-000-times-per-coher-try3.lean](076-fuzzy-dark-matter-oscillates-at-least-30-000-times-per-coher-try3.lean)

## Result

At any point in a halo, a wave dark matter field oscillates in time at its Compton frequency f = mc²/h. Its interference pattern lasts for one coherence time τ = λ/v, which is the time halo particles take to cross one de Broglie wavelength.

If the hypothesis holds, two things follow:

- The field completes at least 3·10⁴ oscillations within one coherence time. Equivalently, the quality factor Q = τ·f is at least 3·10⁴, so any signal at f has a fractional linewidth of at most about 3.3·10⁻⁵.
- The coherence time τ is at least 1.5·10¹² s, which is about 47,000 years.

The exact bounds from the hypothesis are Q ≥ 6.2·10⁴ and τ ≥ 2.6·10¹² s. The proof uses only π ≤ 4, so it states the weaker numbers above.

## How it follows from the hypothesis

1. From the definition of the de Broglie wavelength, λ · (m·eV·v) = 2πħc² exactly (`deBroglie_mul`). The hypothesis does not fix the halo speed v directly. This identity fixes it in terms of λ and m.
2. The hypothesis gives m ≥ 1e-22 eV and λ ≥ kpc/10. So the combination A = λ·m·eV is at least (kpc/10)(1e-22 eV) ≈ 4.9·10⁻²³ J·m (`hA`).
3. Coherence time: τ = λ/v. Step 1 gives v = 2πħc²/A, so τ = λA/(2πħc²). Steps 2 and 1, together with π ≤ 4, give τ ≥ 1.5·10¹² s. The Lean proof argues by contradiction: if λ < 1.5·10¹² v, multiply both sides by A and substitute step 1.
4. Quality factor: τ·f = (λ/v)(m·eV/(2πħ)) = A/(2πħ v). Substituting step 1 gives A²/((2πħ)(2πħc²)), which equals (c/v)². Step 2 then gives Q ≥ 3·10⁴. As in step 3, the proof multiplies the negated inequality by A and uses step 1 together with the bounds on π and on A².
5. Steps 3 and 4 hold for any π' with 0 < π' ≤ 4 (the lemma `core`). `main` applies them with π' = Real.pi.

## Why the hypothesis is needed

Take a spin-0 particle with mass 1e-22 eV that makes up all of the dark matter but moves at v = 2·10⁸ m/s. Then:

- λ ≈ 2·10¹⁶ m, far below the kpc scale.
- The coherence time is about 10⁸ s, so the first clause fails.
- Q = (c/v)² ≈ 2, so the second clause also fails.

Here the mass is inside the hypothesised range but the wavelength clause fails, and so does the result. `needs` proves this.

```lean
/-- Frequency (Hz) at which the dark-matter field oscillates in time:
    rest energy over Planck's constant, f = m c² / (2πħ). -/
def fieldFreq (w : World) : ℝ :=
  w.massEV * eV / (2 * Real.pi * hbar)

/-- Coherence time (s): time for halo particles to cross one de Broglie
    wavelength, after which the interference pattern is reshuffled. -/
def coherenceTime (w : World) : ℝ :=
  deBroglie w / w.vHalo

/-- Number of field oscillations within one coherence time
    (the quality factor of the dark-matter signal). -/
def qualityFactor (w : World) : ℝ :=
  coherenceTime w * fieldFreq w

/-- The field rings for at least 3e4 cycles per coherence time, and the
    coherence time is at least 1.5e12 seconds. -/
def Result (w : World) : Prop :=
  3e4 ≤ qualityFactor w ∧ 1.5e12 ≤ coherenceTime w
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The headline English claim says the same thing as `Result`: Q ≥ 3e4 and τ ≥ 1.5e12 s. The prose adds things the Lean statement does not contain: a linewidth reading (about 3.3e-5), the sharper bounds (6.2e4 and 2.6e12 s), and the 47,000-year conversion. These are side remarks, not the claim itself. They don't overstate it, so this passes.
- **FROM_WILD.** The calculation reduces to Q = (c/v)² and τ = λ/v. The only thing the hypothesis contributes is an upper bound on speed. The wavelength clause, λ ≥ kpc/10, combined with m ≥ 1e-22 eV gives v ≲ 1.2e6 m/s ≈ c/250. That is just "halo particles are non-relativistic," and real halo speeds are about 2e5 m/s, well below that. The wild parts play no role:
  - The bosonic spin (`Even twiceSpin`) is never used.
  - `fraction = 1` is never used.
  - "Quantum mechanics at galactic scales" is never used. The wavelength clause serves only as a roundabout way to cap v.
  
  The `needs` witness proves little. It takes v = 2e8 m/s, a relativistic speed where the model's non-relativistic de Broglie formula doesn't apply anyway, so it shows a broken edge case rather than a real dependence. Q ≈ (c/v)² ≈ 10⁶, independent of mass, is the standard result for any wave-like dark matter (axions included) moving at virial speeds. The coherence time is the standard τ ~ h/(m v²), evaluated at the low end of the mass range. In short, this is kinematics plus "v ≪ c." Lean only re-derives a weaker version of a textbook number.
- **NOVELTY.** One standard web search found it to be well established. The literature states Q ≈ v⁻² ≈ 10⁶ for ultralight dark matter, independent of mass, and gives the coherence time T_coh ≈ 1/(m v²) and the field oscillating at the Compton frequency f = mc²/h. The sources below give these directly. The Lean bounds are weaker than these standard values, because of the loose wavelength window and using π ≤ 4.
- **Verdict:** not worth keeping. It is correctly formalised but trivial, and it does not test the hypothesis.

Sources:
- [arXiv:1908.04797 (Carney et al., mechanical quantum sensors for ultralight dark matter)](https://arxiv.org/pdf/1908.04797)
- [arXiv:1905.13650 (Centers et al., stochastic amplitude, Compton frequency)](https://arxiv.org/pdf/1905.13650v4)
- [arXiv:2412.20623 (Q = v⁻² ≈ 10⁶, independent of mass)](https://arxiv.org/pdf/2412.20623)
- [Nature Communications s41467-021-27632-7 (2π ambiguity in the coherence-time convention)](https://dx.doi.org/10.1038/s41467-021-27632-7)
- [arXiv:2601.00955 (refinement of the coherence time)](https://arxiv.org/html/2601.00955v1)
