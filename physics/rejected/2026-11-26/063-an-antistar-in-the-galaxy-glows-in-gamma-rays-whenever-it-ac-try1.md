# An antistar in the galaxy glows in gamma rays whenever it accretes, within the rest-mass bound

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-11-26
- Status: REJECTED
- Lean: [063-an-antistar-in-the-galaxy-glows-in-gamma-rays-whenever-it-ac-try1.lean](063-an-antistar-in-the-galaxy-glows-in-gamma-rays-whenever-it-ac-try1.lean)

## Result
Some source inside the Milky Way has a gamma-ray luminosity that:
- is strictly positive whenever ordinary interstellar matter falls onto it at any nonzero rate, and
- never exceeds the full rest-mass energy budget of annihilation, L_γ ≤ 2 Ṁ c².

So at least one star in the galaxy cannot accrete matter without giving itself away as a gamma-ray source. Its brightness is capped only by complete conversion of the accreted mass plus an equal mass of the star's own material.

## How it follows from the hypothesis
1. The hypothesis gives a source s inside the Milky Way with negative baryon number, so s is made of antibaryons.
2. The annihilation law of the model, with negative baryon number selecting the first branch, fixes L_γ(s) = 2 f Ṁ c².
3. Positivity: if Ṁ > 0, then f > 0 (from the model), Ṁ > 0 and c² > 0. A product of positive factors is positive, so L_γ(s) > 0.
4. Upper bound: f ≤ 1, Ṁ ≥ 0 and c² ≥ 0. Multiplying f ≤ 1 by the nonnegative factor Ṁ c² gives 2 f Ṁ c² ≤ 2 Ṁ c².

## Why the hypothesis is needed
Take a galaxy with one ordinary star (baryon number +1, born in a matter domain) at the centre, accreting 1 kg/s. In the model, annihilation happens only on antistars, so its gamma luminosity is 0. The only source in the galaxy accretes and stays dark in gamma rays, so the Result fails there. The positive luminosity comes only from the source being made of antimatter, which is what the hypothesis supplies.

```lean
/-- Some source in the Milky Way must shine in gamma rays as soon as anything accretes onto it,
with luminosity bounded by the full rest-mass energy 2 Ṁ c² of the annihilating pair. -/
def Result (w : World) : Prop :=
  ∃ s : Fin w.nSrc, w.inMilkyWay s ∧
    (0 < w.accretion s → 0 < w.gammaLum s) ∧
    w.gammaLum s ≤ 2 * w.accretion s * lightSpeed ^ 2
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The "## Result" section agrees with the Lean `Result`: there is a source in the Milky Way with Ṁ>0 → L_γ>0 and L_γ ≤ 2Ṁc². But the title says "An antistar in the galaxy glows…", and `Result` never says the source is an antistar. It doesn't mention baryon number or η at all. So the headline claims more than was proved. The line "capped only by complete conversion of the accreted mass plus an equal mass of the star's own material" reads physics into the model that it doesn't contain. It also doesn't fit the existential statement. I was unsure, so per the rule the answer is NO.
- **FROM_WILD.** All of the physics is in the `annihilation` field of `World`, a modelling assumption that sets L_γ = 2fṀc² when baryonNumber < 0. The hypothesis does only one thing: it supplies a source with negative baryon number, which picks that branch of the `if`. That is a trivial use of the hypothesis. Positivity then comes from f>0 and c²>0, and the upper bound from f ≤ 1. Both are bounds put in by hand. The `eta`/`origin`/`inherit` structure (the part about primordial domains surviving the Big Bang, which is the wild part) plays no role in the proof. In practice the Result restates the model's annihilation law for any one antistar. The counterexample in "why the hypothesis is needed" only shows that the `if` has an else-branch.
- **NOVELTY.** This is the standard starting point of antistar searches. Dupourqué et al. 2021 (PRD 103, 083016) model accreting antistars as point gamma-ray sources whose annihilation luminosity scales with the Bondi accretion rate. They look for spectra peaking near 70 MeV and use 14 Fermi-LAT candidates to set the limit of about 2.5 antistars per 10⁶ stars. The idea goes back at least to astro-ph/0007180. The Result is weaker than that work, since it has no spectrum and no rate, only "L_γ>0 if Ṁ>0".
- Search run: "antistars accretion annihilation gamma-ray luminosity Fermi candidates Dupourque".
- Sources: [arXiv:2103.10073](https://arxiv.org/abs/2103.10073), [APS Physics summary](https://physics.aps.org/articles/pdf/10.1103/Physics.14.s50), [HEASARC HEAPOW](https://heasarc.gsfc.nasa.gov/docs/objects/heapow/archive/stars/antistars_fermi.html), [astro-ph/0007180](https://arxiv.org/abs/astro-ph/0007180), [Scientific American](https://www.scientificamerican.com/article/stars-made-of-antimatter-might-be-lurking-in-the-universe/), [Physics World](https://physicsworld.com/a/are-antimatter-stars-firing-bullets-of-antihelium-at-earth).
- **Verdict:** not worth keeping. It reads a hand-coded model field back out through a trivial use of the hypothesis, and the physics has been in the literature since 2000/2021.
