# A Milky Way antistar turns infalling matter into gamma rays at efficiency 2f

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [063-a-milky-way-antistar-turns-infalling-matter-into-gamma-rays-try1.lean](063-a-milky-way-antistar-turns-infalling-matter-into-gamma-rays-try1.lean)

## Result
If the hypothesis holds, the Milky Way contains a source that acts as an annihilation engine. Its gamma-ray luminosity is exactly L_γ = 2·f·Ṁ·c², where Ṁ is the rate at which ordinary interstellar matter falls onto it and f is the gamma fraction. Three facts follow:
1. Any nonzero inflow of interstellar matter makes the source shine in gamma rays (Ṁ > 0 implies L_γ > 0).
2. Its gamma output never exceeds the full rest energy of matter and antimatter combined, 2Ṁc². This is the most any accretion-powered source could reach, far above hydrogen fusion's 0.7% of rest mass.
3. Its gamma output always equals 2f times the rest energy of the matter it accretes, with no free parameter.

So the gamma-ray luminosity of such a star is fixed by its accretion rate alone. This is why the Fermi gamma-ray survey can turn into upper limits on antistars.

## How it follows from the hypothesis
1. The hypothesis gives a source s that lies inside the Milky Way and has negative baryon number.
2. The model's annihilation law says L_γ(s) = 2 f Ṁ c² whenever the baryon number is negative. Applying this law to s gives the exact luminosity formula.
3. Since f > 0, c > 0 and Ṁ > 0, the product 2 f Ṁ c² is strictly positive. So any accretion makes the source glow in gamma rays.
4. Since f ≤ 1 and Ṁ c² ≥ 0, we get (1 − f)·Ṁc² ≥ 0. This gives 2 f Ṁ c² ≤ 2 Ṁ c².

## Why the hypothesis is needed
Take a world with one ordinary star (baryon number +1, born in a matter domain) that accretes 1 kg/s. For an ordinary star the model's annihilation law gives zero gamma luminosity. The required equality would then read 0 = 2·1·1·c², which is false. So without an antistar the exact annihilation luminosity law does not hold for any Milky Way source.

```lean
/-- Some Milky Way source radiates gamma rays at exactly the annihilation rate 2 f Ṁ c²,
glows whenever it accretes, and never exceeds the full rest energy 2 Ṁ c². -/
def Result (w : World) : Prop :=
  ∃ s : Fin w.nSrc, w.inMilkyWay s ∧
    w.gammaLum s = 2 * w.gammaFrac * w.accretion s * lightSpeed ^ 2 ∧
    (0 < w.accretion s → 0 < w.gammaLum s) ∧
    w.gammaLum s ≤ 2 * w.accretion s * lightSpeed ^ 2
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails.** The English overclaims in four ways:
  - **The title says the source is an antistar.** `Result` doesn't say that. It only says some Milky Way source meets the luminosity equality. Any world with a source where accretion = 0 and gammaLum = 0 meets it, matter or antimatter.
  - **"With no free parameter."** False: f (gammaFrac) is a free model parameter.
  - **"Fixed by its accretion rate alone."** Also false, because L_γ depends on f as well.
  - **Claims Result doesn't make.** The comparison to hydrogen fusion's 0.7% and the line that this is "why the Fermi survey can turn into upper limits" are commentary, not part of `Result`.
- **FROM_WILD fails.** `Result` is the `annihilation` structure field applied to the witness s, plus the field `0 < f ≤ 1` and simple arithmetic. The hypothesis is only used to supply an s with baryonNumber < 0, which selects the `if` branch. That is a direct instance of a modelling assumption, not a physical consequence of antistars.
  - Nothing here is about what is actually wild in the claim: patchy baryogenesis, primordial antimatter domains surviving, or the `eta`/`origin`/`inherit` structure. Those parts are never used.
  - The "why the hypothesis is needed" argument shows only that the axiom is a piecewise definition. It also doesn't hold up: a matter star with Ṁ = 0 satisfies `Result` (0 = 0), so `Result` doesn't need the hypothesis at all.
  - The physics content, L_γ = 2fṀc² ≤ 2Ṁc², is just E = mc² bookkeeping for annihilation.
- **NOVELTY: KNOWN.** Gamma-ray emission from annihilation of interstellar matter accreting onto antistars is the premise of the Fermi-LAT antistar search. That search found 14 candidates and set an upper limit on the local antistar fraction of 1.6×10⁻⁴ at 95% confidence (for 10 solar-mass antistars).
  - The search didn't return the paper's equations, so I haven't checked whether it states this exact formula. The formula is still standard annihilation energetics, not a new result.
  - Search: "Dupourqué 2021 antistars Fermi gamma-ray luminosity accretion annihilation Bondi".
  - URLs: https://arxiv.org/abs/2103.10073 ; https://physics.aps.org/articles/pdf/10.1103/Physics.14.s50 ; https://physicsworld.com/?p=94541 ; https://pos.sissa.it/395/613
- **Verdict: discard.** The result is a tautology from an axiom, and the English description overclaims.
