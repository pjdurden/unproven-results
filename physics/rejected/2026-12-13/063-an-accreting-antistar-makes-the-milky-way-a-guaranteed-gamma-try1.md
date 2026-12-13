# An accreting antistar makes the Milky Way a guaranteed gamma-ray source

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [063-an-accreting-antistar-makes-the-milky-way-a-guaranteed-gamma-try1.lean](063-an-accreting-antistar-makes-the-milky-way-a-guaranteed-gamma-try1.lean)

## Result
Suppose every source in the Milky Way accretes ordinary interstellar matter at a rate of at least Ṁ₀ (in kg/s). Then the total annihilation gamma-ray luminosity of all Milky Way sources together is at least 2 f Ṁ₀ c². Here f is the gamma-ray fraction of the annihilation energy and c is the speed of light.

This gives a hard lower bound on the galaxy's gamma-ray output that depends only on a floor on accretion, not on how many antistars there are or where they sit. Since c² ≈ 9 × 10¹⁶ m²/s², an accretion floor of just 10⁻¹⁰ kg/s with f near 1 already forces more than 10⁷ W of annihilation gamma rays. That figure is just the formula evaluated; it is not proved in Lean.

## How it follows from the hypothesis
1. Every source's gamma luminosity is nonnegative (`gammaLum_nonneg`). In the annihilation law, the luminosity is either 0 or 2 f Ṁ c², and f > 0, Ṁ ≥ 0, c² ≥ 0.
2. The hypothesis gives a source s inside the Milky Way with negative baryon number.
3. Because the baryon number of s is negative, the annihilation law gives L_γ(s) = 2 f Ṁ(s) c².
4. The accretion floor gives Ṁ₀ ≤ Ṁ(s). Multiplying by the nonnegative factors 2f and c² gives 2 f Ṁ₀ c² ≤ L_γ(s).
5. s is one of the galactic sources being summed, and every term in the sum is nonnegative (step 1). So L_γ(s) is at most the galactic total (`Finset.single_le_sum`).

## Why the hypothesis is needed
Without an antistar, no source annihilates, so every gamma luminosity is 0 and the galactic total is 0. Take `accWorld`: one ordinary star at the galactic centre that accretes 1 kg/s. With Ṁ₀ = 1 the accretion floor holds, but the claimed bound would say 2 · 299792458² ≤ 0, which is false. The bound comes entirely from antimatter in the galaxy; accretion onto ordinary stars contributes nothing.

```lean
/-- The total annihilation gamma-ray luminosity (W) of all sources inside the Milky Way. -/
def galacticGammaLum (w : World) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun t : Fin w.nSrc => ‖w.pos t‖ ≤ w.galRadius), w.gammaLum s

/-- If every Milky Way source accretes ordinary matter at a rate of at least `M0` (kg/s),
then the Milky Way's total annihilation gamma luminosity is at least `2 f M0 c²`. -/
def Result (w : World) : Prop :=
  ∀ M0 : ℝ, (∀ s, w.inMilkyWay s → M0 ≤ w.accretion s) →
    2 * w.gammaFrac * M0 * lightSpeed ^ 2 ≤ galacticGammaLum w
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English text says what Result says. The title includes the antistar premise, which is fine because the theorem is Hypothesis → Result. The figure of about 10⁷ W is labelled as the formula evaluated, not proved in Lean. Checking it: 2·1·10⁻¹⁰·9×10¹⁶ ≈ 1.8×10⁷ W, so it is right. One small overstatement: "guaranteed gamma-ray source" only holds when Ṁ₀ > 0.
- **FROM_WILD.** The wild part of the hypothesis is not what makes this true. All the physics sits in the `annihilation` field, a modelling assumption that L_γ = 2fṀc² whenever baryon number is negative. The hypothesis is used only to produce one witness `s` with `baryonNumber s < 0`. The proof then reads that witness's luminosity off the assumed law and bounds the sum below by one nonnegative term. The conjunct `eta (origin s) < 0` is never used, and that is the part saying an antimatter domain survived baryogenesis. So the theorem is the modelling assumption applied to one instance, plus `Finset.single_le_sum`. It shows nothing new about patchy baryogenesis or antihelium. The "why the hypothesis is needed" argument only shows the model gives ordinary stars zero luminosity by definition. It is also a weak bound: the total is at least the output of one antistar.
- **NOVELTY.** Annihilation gamma luminosity from accretion onto antistars, L ∝ Ṁc², is the standard tool used to constrain antistars:
  - Dupourqué et al. 2021 use Bondi-accretion gamma luminosity with 10 years of Fermi-LAT data to set limits on how many antistars there can be ([arXiv:2103.10073](https://www.arxiv.org/pdf/2103.10073)).
  - A 2014 paper estimates about 3·10³⁵ (M/M☉)² v₆⁻³ erg/s for a Bondi-accreting antistar ([arXiv:1401.7258](https://arxiv.org/pdf/1401.7258)).
  - A 2021 X-ray paper estimates about 10³² erg/s of annihilation luminosity from Bondi accretion for a main-sequence antistar ([arXiv:2109.12699](https://arxiv.org/pdf/2109.12699)).
  - A review cites a Bondi-accretion limit of N̄*/N* < 4·10⁻⁵ within 150 pc of the Sun ([arXiv:2112.15255](https://arxiv.org/pdf/2112.15255)).
- **Verdict:** not worth keeping. It is a trivial instance of an assumed law, and the idea is already in the literature.
- **Search run:** "antistar Bondi accretion annihilation gamma-ray luminosity Dupourque Fermi".
