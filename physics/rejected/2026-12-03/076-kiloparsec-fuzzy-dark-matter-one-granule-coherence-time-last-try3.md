# Kiloparsec fuzzy dark matter: one granule coherence time lasts at least 30,000 field oscillation periods

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [076-kiloparsec-fuzzy-dark-matter-one-granule-coherence-time-last-try3.lean](076-kiloparsec-fuzzy-dark-matter-one-granule-coherence-time-last-try3.lean)

## Result
Take a world where dark matter is a boson of mass 1e-22 to 1e-20 eV with a de Broglie wavelength of 0.1 to 10 kpc. In that world the halo has two time scales:

- **Compton period**, T_C = 2πħ/(mc²). The field oscillates at this period.
- **Granule coherence time**, τ = λ/v. This is the time a particle takes to cross one de Broglie wavelength, which is how long the interference granules take to reshuffle.

The result is τ ≥ 3·10⁴ · T_C. So the granule pattern only changes after at least thirty thousand fast oscillations of the field. This gap in time scales is what justifies describing the halo with a slowly varying non-relativistic envelope, the Schrödinger-Poisson picture. The hypothesis says nothing directly about halo speeds. This bound comes from combining two of its parts: the lower bound on the mass and the lower bound on the wavelength.

## How it follows from the hypothesis
1. Start from two parts of the hypothesis: 1e-22 eV ≤ m and kpc/10 ≤ λ = 2πħc²/(m·eV·v). Clearing the positive denominator gives (kpc/10)·m·eV·v ≤ 2πħc².
2. Use m ≥ 1e-22 on the left and π ≤ 4 on the right. This gives (kpc/10)·1e-22·eV·v ≤ 8ħc², so v ≤ 1.54·10⁶ m/s. The halo must be non-relativistic, with v below about c/195.
3. Squaring gives 3·10⁴·v² ≤ 3·10⁴·(1.54·10⁶)² ≈ 7.1·10¹⁶ < c² ≈ 8.99·10¹⁶.
4. The ratio is exact: τ/T_C = (λ/v)/(2πħ/(mc²)) = c²/v². In the proof, the left side multiplied by m·eV·v² simplifies to 2πħ·(3·10⁴ v²). Step 3 then gives the inequality.

## Why the hypothesis is needed
Since τ/T_C = (c/v)², the result is equivalent to a bound on the halo speed. A general World only requires v < c. With m = 1 eV and v = 10⁸ m/s, the ratio (c/v)² is about 9, far below 3·10⁴, so the Result fails (`needs`). The speed bound appears only when two parts of the hypothesis are used together: the lower mass bound and the kiloparsec-scale wavelength.

```lean
/-- Compton period of the field oscillation, 2πħ/(m c²), in seconds. -/
def comptonPeriod (w : World) : ℝ :=
  2 * Real.pi * hbar / (w.massEV * eV)

/-- Granule coherence time: time to cross one de Broglie wavelength, in seconds. -/
def coherenceTime (w : World) : ℝ :=
  deBroglie w / w.vHalo

def Result (w : World) : Prop :=
  3e4 * comptonPeriod w ≤ coherenceTime w
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English claim says τ ≥ 3·10⁴·T_C, where T_C = 2πħ/(mc²) and τ = λ/v. That is exactly what `Result` states. The extra wording (granules "reshuffling", this "justifying" Schrödinger–Poisson) is interpretation only. It does not claim anything beyond the Lean statement.
- **FROM_WILD:** The answer is NO. Using the definitions, τ/T_C = c²/v² identically. So `Result` is just the speed bound v ≤ c/√(3·10⁴) ≈ c/173. The proof gets this bound only from the numerical window the hypothesis sets: λ = h/(mv) ≥ 0.1 kpc and m ≥ 1e-22 eV together give v ≲ 1.5·10⁶ m/s. That is arithmetic on the parameter ranges, i.e. kinematics of de Broglie wavelengths. Nothing uses the physical content of fuzzy dark matter: no wave dynamics, no solitons, no suppression of small halos, and the boson condition and fraction = 1 are never used. Any species given that mass and wavelength window would satisfy the bound in the same way, so the hypothesis enters only as a set of instantiated numbers. The physical conclusion is also weak. It shows only that the halo moves slower than about c/173, while real halos have v ≈ 10⁻³c, which gives a ratio of about 10⁶. The fact that `needs` fails at v = 10⁸ m/s only shows that a generic World allows relativistic speeds. It does not show that the wild part of the hypothesis is doing any work.
- **NOVELTY:** This is textbook. The fuzzy dark matter field oscillates at its Compton frequency mc²/ħ. The granule/coherence time is about λ_dB/v ≈ ħ/(mv²). Their ratio (c/v)² ≫ 1 is the standard reason the non-relativistic envelope (Schrödinger–Poisson) description is used. Hui's review lays out the de Broglie and Compton scales, and λ_dB/λ_C = c/v follows directly from them. The 2025 review by Eberhardt & Ferreira defines the Compton time ħ/(mc²). My search did not turn up a passage from either review that states the (c/v)² time ratio word for word. I still mark it KNOWN because it is a one-line consequence of definitions that both reviews give.
- **Search:** "fuzzy dark matter Compton oscillation frequency vs coherence time ratio (c/v)^2 Hui review".
- **Verdict:** Not worth keeping. It restates a definitional identity plus a trivial non-relativistic speed bound.

Sources:
- [Hui, Wave Dark Matter, ARA&A 2021 (arXiv:2101.11735)](https://arxiv.org/abs/2101.11735v1)
- [Annual Reviews version](https://www.annualreviews.org/doi/10.1146/annurev-astro-120920-010024)
- [Eberhardt & Ferreira, Ultralight fuzzy dark matter review (arXiv:2507.00705)](https://arxiv.org/pdf/2507.00705)
- [Hui, Ostriker, Tremaine, Witten 2016 (arXiv:1610.08297)](https://arxiv.org/abs/1610.08297)
