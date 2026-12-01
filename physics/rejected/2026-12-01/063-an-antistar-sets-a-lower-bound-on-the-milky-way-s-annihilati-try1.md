# An antistar sets a lower bound on the Milky Way's annihilation gamma-ray glow

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [063-an-antistar-sets-a-lower-bound-on-the-milky-way-s-annihilati-try1.lean](063-an-antistar-sets-a-lower-bound-on-the-milky-way-s-annihilati-try1.lean)

## Result
Suppose every star inside the Milky Way accretes ordinary interstellar matter at a rate of at least ṁ kg/s. Then the total annihilation gamma-ray luminosity of the Milky Way's stars is at least 2·f·ṁ·c². Here f is the fraction of annihilation energy released as gamma rays. This holds for every lower bound ṁ. So any confirmed accretion floor for galactic stars predicts a gamma-ray flux that observations must see. If that signal is absent, the hypothesis is ruled out.

## How it follows from the hypothesis
1. The hypothesis gives a source s inside the Milky Way with negative baryon number, so s is an antistar.
2. By assumption, s accretes at a rate Ṁ_s ≥ ṁ.
3. Every term of the Milky Way sum is non-negative:
   - A source outside the galaxy contributes 0.
   - An ordinary star contributes 0 by the annihilation law.
   - An antistar contributes 2·f·Ṁ·c², which is ≥ 0 because f > 0 and Ṁ ≥ 0.
4. Since every term is non-negative, the whole sum is at least the term for s.
5. s lies in the Milky Way and has negative baryon number, so its term is 2·f·Ṁ_s·c².
6. Multiplying Ṁ_s ≥ ṁ by the non-negative factor 2·f·c² gives 2·f·ṁ·c² ≤ 2·f·Ṁ_s·c² ≤ total glow.

## Why the hypothesis is needed
Take a galaxy that holds only matter: one ordinary star at the centre, born in a matter domain, accreting 1 kg/s, with f = 1. Every Milky Way star accretes at least 1 kg/s. But the annihilation law gives zero gamma-ray luminosity for an ordinary star, so the total glow is 0, which is less than 2·c² W. Accretion alone produces no annihilation glow. The bound only holds if an antistar is present in the galaxy.

```lean
/-- Total annihilation gamma-ray luminosity of sources inside the Milky Way is at least
`2 f ṁ c²` whenever every Milky Way source accretes at least `ṁ`. -/
def Result (w : World) : Prop :=
  ∀ m : ℝ, (∀ s, w.inMilkyWay s → m ≤ w.accretion s) →
    2 * w.gammaFrac * m * lightSpeed ^ 2 ≤
      ∑ s, (if ‖w.pos s‖ ≤ w.galRadius then w.gammaLum s else 0)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English text claims more than the Lean `Result` proves.
  - `Result` (taken with the hypothesis) only bounds a sum of model luminosities in watts. The English talks about a "predicted gamma-ray flux that observations must see" and says "if that signal is absent, the hypothesis is ruled out." None of that is in the Lean: there is no flux, distance, detector or observation, and no contrapositive tying a measured absence to ¬Hypothesis.
  - The "accretion floor" the English calls "confirmed" is just a universally quantified `m` in `Result`. Nothing confirms it.
  - The section "Why the hypothesis is needed" uses a different world (accretion 1 kg/s). `notAlways` actually uses `plainWorld` with accretion 0. That part is decoration, not something that was proved.
- **From the wild part.** No. The bound comes entirely from the modelling axiom `annihilation`, which is written into `World` as `gammaLum s = 2·f·Ṁ_s·c²` whenever `baryonNumber s < 0`, plus non-negativity. The hypothesis only supplies one index `s` to plug in. The result is "one non-negative term is at most the sum," applied to a term the model defines.
  - The "wild" part is that antimatter domains survived baryogenesis, i.e. `eta (origin s) < 0`. That is never used; `inherit` makes it redundant with `baryonNumber s < 0` anyway.
  - The physics (accretion → annihilation luminosity) is assumed, not derived. The bound is also very weak. Any real accretion law gives Ṁ_s directly, and the minimum-over-stars ṁ adds nothing. This is a restatement of the model axiom in the presence of one witness.
- **Novelty.** Gamma-ray emission from antistars accreting ordinary interstellar gas (Bondi-Hoyle accretion, with an annihilation spectrum peaking around 70 MeV) is exactly the method of the cited sources:
  - Dupourqué, Tibaldo & von Ballmoos 2021 ([arXiv:2103.10073](https://arxiv.org/abs/2103.10073)) use it to turn 14 Fermi candidates into an upper limit on antistars.
  - Earlier work does the same: [astro-ph/0007180](https://arxiv.org/abs/astro-ph/0007180) and [arXiv:1401.7258](https://arxiv.org/pdf/1401.7258).
  - Coverage: [APS Physics synopsis](https://physics.aps.org/articles/pdf/10.1103/Physics.14.s50), [Physics World](https://physicsworld.com/?p=94541), [HEASARC](https://heasarc.gsfc.nasa.gov/docs/objects/heapow/archive/stars/antistars_fermi.html).
- Search used: "antistars gamma-ray luminosity accretion interstellar matter annihilation Fermi Dupourque".
- **Verdict:** not worth keeping.
