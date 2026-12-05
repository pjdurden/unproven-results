# An antistar in the Milky Way turns accreted gas into gamma rays at more than 10^17 W per kg/s

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [063-an-antistar-in-the-milky-way-turns-accreted-gas-into-gamma-r-try1.lean](063-an-antistar-in-the-milky-way-turns-accreted-gas-into-gamma-r-try1.lean)

## Result
If the hypothesis holds, some source inside the Milky Way has a gamma-ray luminosity of exactly L = 2 f Ṁ c². Here Ṁ is the rate at which ordinary interstellar gas falls onto it and f is the fraction of annihilation energy that comes out as gamma rays. Since 2c² ≈ 1.8 × 10^17 J/kg, that luminosity is at least 10^17 · f · Ṁ watts. So every kilogram per second of gas the source accretes gives off more than 10^17 f watts of gamma rays. That is twice the total rest energy of the infalling gas, scaled by f. No ordinary star in the model does this.

## How it follows from the hypothesis
1. The hypothesis gives a source s with ‖pos s‖ ≤ galRadius, so s is inside the Milky Way. It also gives baryonNumber s < 0, so s is made of antibaryons.
2. The annihilation law says L_γ(s) is 2 f Ṁ c² when the baryon number is negative and 0 otherwise. With baryonNumber s < 0 the first branch applies, which gives L_γ(s) = 2 f Ṁ(s) c² exactly.
3. Evaluating with c = 299792458 m/s gives 2c² = 179751035747363528 > 10^17.
4. The modelling assumptions give f > 0 and Ṁ ≥ 0, so f·Ṁ ≥ 0. Multiplying step 3 by f·Ṁ gives 10^17 f Ṁ ≤ 2c² f Ṁ = L_γ(s).

## Why the hypothesis is needed
Take a world with a single ordinary star (baryon number +1, born in a matter domain) at the galactic centre. It accretes 1 kg/s of interstellar gas and has f = 1. The annihilation law forces its gamma-ray luminosity to be 0, but 2 f Ṁ c² = 2c² ≠ 0. So no source in that world obeys the luminosity law, and Result fails there. Ordinary matter falling onto ordinary matter releases no annihilation energy. The large gamma-ray output appears only when an antimatter star exists in the Galaxy.

```lean
/-- Some source in the Milky Way converts accreted interstellar matter into gamma rays
with luminosity exactly 2 f Ṁ c², hence at least 10^17 · f · Ṁ watts. -/
def Result (w : World) : Prop :=
  ∃ s : Fin w.nSrc, w.inMilkyWay s ∧
    w.gammaLum s = 2 * w.gammaFrac * w.accretion s * lightSpeed ^ 2 ∧
    (10 : ℝ) ^ 17 * w.gammaFrac * w.accretion s ≤ w.gammaLum s
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails in three ways.**
  - (a) The English title says "more than 10^17 W per kg/s", but Result only proves ≤. When f·Ṁ = 0, which the model allows (Ṁ ≥ 0), the two sides are equal and nothing is "more than".
  - (b) "No ordinary star in the model does this" is false. Take an ordinary star with accretion = 0. Its gammaLum is 0, which equals 2f·0·c², and 10^17·f·0 ≤ 0. So Result holds in a world with no antistar. The counterexample in the "why the hypothesis is needed" section only works because it picks Ṁ = 1 kg/s.
  - (c) Result does not state that the source is an antistar or that the energy comes from annihilation. It only states a luminosity equation and a bound. The English story of "turns accreted gas into gamma rays" and "twice the rest energy" is more than the formal statement says.
- **FROM_WILD fails.** All the physics in Result is the structure field `annihilation`, which assumes L_γ = 2fṀc² when the baryon number is negative. The hypothesis only supplies `baryonNumber s < 0` to pick that branch. After that, the rest is arithmetic: 2c² ≈ 1.8×10^17 > 10^17, multiplied by f·Ṁ ≥ 0. The η/primordial-domain part of the hypothesis, which is the actual wild claim (patchy baryogenesis), is never used. Result is a restatement of a modelling assumption with a numeric bound added. It is also vacuous for accretion = 0, as shown above.
- **NOVELTY: known.** The idea that an antistar accreting interstellar matter gives L_γ ∝ Ṁc² (Bondi–Hoyle accretion followed by annihilation) is the standard way to look for antistars. Dupourqué, Tibaldo & von Ballmoos (2021) use it to pick 14 Fermi-LAT candidates and set limits. The review in arXiv:1401.7258 gives L ~ 3×10^35 (M/M☉)² v6⁻³ erg/s from Bondi–Hoyle accretion. arXiv:2106.11203 also ties annihilation luminosity to the accretion rate. The 10^17 W per kg/s figure is just 2c², a textbook constant.
- **Verdict:** not worth keeping. It is a modelling axiom read back with a unit conversion, and the English overstates it.

Sources:
- [arXiv:2103.10073 (Dupourqué et al. 2021)](https://arxiv.org/abs/2103.10073)
- [arXiv:1401.7258 – Antimatter in the Universe: Constraints from Gamma-Ray Astronomy](https://arxiv.org/pdf/1401.7258)
- [arXiv:2106.11203 – Antistars or antimatter cores in mirror neutron stars?](https://arxiv.org/abs/2106.11203v1)
- [arXiv:astro-ph/0007180](https://arxiv.org/abs/astro-ph/0007180)
