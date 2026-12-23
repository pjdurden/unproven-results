# An antistar in the Milky Way shines in gamma rays at 2f times the rest-energy rate of the matter it accretes

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [063-an-antistar-in-the-milky-way-shines-in-gamma-rays-at-2f-time-try1.lean](063-an-antistar-in-the-milky-way-shines-in-gamma-rays-at-2f-time-try1.lean)

## Result
Some source inside the Milky Way has a gamma-ray luminosity exactly equal to 2·f·Ṁ·c². Here Ṁ is the rate at which it accretes ordinary interstellar matter, and f is the fraction of annihilation energy that comes out as gamma rays. So the source turns accreted matter into gamma rays with an efficiency of 2f per unit of infalling rest energy. For f > 1/2 that efficiency is above 100%, which no ordinary star can reach. Fusion converts less than 1% of rest mass to energy, and accretion onto compact objects less than about 40%. An antistar can do it because each kilogram that falls in also destroys a kilogram of the star.

## How it follows from the hypothesis
1. The hypothesis gives a source `s` with `‖pos s‖ ≤ galRadius`, so `s` is in the Milky Way. It also gives `baryonNumber s < 0`, so `s` is made of antibaryons.
2. The model's annihilation law says `gammaLum s` equals `2 · gammaFrac · accretion s · c²` when `baryonNumber s < 0`, and `0` otherwise.
3. Since `s` has negative baryon number, the first case applies. That gives the luminosity–accretion relation for this source, which lies in the Milky Way.

## Why the hypothesis is needed
Take a galaxy with one ordinary star (baryon number +1, born in a matter domain) that accretes 1 kg/s, with f = 1. Ordinary matter falling onto ordinary matter does not annihilate, so the star's gamma luminosity is 0. The relation would need 2·1·1·c² ≈ 1.8×10¹⁷ W, so the Result fails in that world. The relation holds only because the source is made of antimatter, and that is exactly what the hypothesis supplies.

```lean
/-- Some galactic source radiates gamma rays at 2f times the rest-energy flux of the
ordinary matter it accretes. -/
def Result (w : World) : Prop :=
  ∃ s : Fin w.nSrc, w.inMilkyWay s ∧
    w.gammaLum s = 2 * w.gammaFrac * w.accretion s * lightSpeed ^ 2
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails.** The Lean `Result` only says that some source in the Milky Way satisfies `gammaLum s = 2·f·accretion s·c²`. It does not say the source is an antistar, which the English title and summary claim. It also says nothing about efficiency "above 100%" or about ordinary stars being unable to reach it. Those are extra claims.
- **The Result can be true without any antistar.** If accretion is 0, both sides of the equation are 0, so an ordinary star satisfies it. `plainWorld` is the counterexample: an ordinary star with `accretion = 0` and `gammaLum = 0` gives 0 = 2·1·0·c², so `Result plainWorld` holds while `Hypothesis plainWorld` is false. The "Why the hypothesis is needed" argument only works because it changes the accretion to 1 kg/s. In general the Result does not need the hypothesis.
- **Where the content comes from.** Even where the hypothesis is used, it only picks the `baryonNumber s < 0` case of the `annihilation` field. That field is a modelling assumption that already states the formula L_γ = 2fṀc². So the "result" just reads back one case of an assumption built into the model. Nothing about antimatter domains surviving from the Big Bang (the wild part) does any work, and the `inherit`/`eta` part goes unused.
- **The physics is textbook.** The formula is just "matter plus an equal mass of antimatter → 2Ṁc² of energy, a fraction f of it as gamma rays". The literature already uses this exact model: ordinary matter accreting onto an antistar by Bondi–Hoyle–Littleton accretion powers the annihilation luminosity, which is the basis of the Fermi limits (Dupourqué, Tibaldo & von Ballmoos 2021). Earlier work on Bondi accretion onto antistars and its gamma-ray/X-ray signatures goes back to the 2000s.
- **Verdict:** not worth keeping. It restates a modelling assumption, it is true without the hypothesis when accretion is zero, and the formula is well known.
- **Search:** "antistar gamma-ray luminosity accretion annihilation Bondi Dupourque Fermi". Sources: [arXiv:2103.10073](https://arxiv.org/abs/2103.10073), [APS Physics summary](https://physics.aps.org/articles/pdf/10.1103/Physics.14.s50), [arXiv:astro-ph/0007180](https://arxiv.org/abs/astro-ph/0007180), [arXiv:2109.12699 (X-ray signature of antistars)](https://arxiv.org/pdf/2109.12699), [arXiv:2112.15255](https://arxiv.org/pdf/2112.15255), [arXiv:1401.7258](https://arxiv.org/pdf/1401.7258)
