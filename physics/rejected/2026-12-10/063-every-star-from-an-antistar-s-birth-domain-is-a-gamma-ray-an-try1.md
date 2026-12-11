# Every star from an antistar's birth domain is a gamma-ray annihilation source at no less than 1.79e17 W per kg/s of accreted matter

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [063-every-star-from-an-antistar-s-birth-domain-is-a-gamma-ray-an-try1.lean](063-every-star-from-an-antistar-s-birth-domain-is-a-gamma-ray-an-try1.lean)

## Result
Some source in the Milky Way has the following property. Every star in the model that formed in the same primordial domain shines in annihilation gamma rays with luminosity exactly L_γ = 2 f Ṁ c². Here Ṁ is that star's own accretion rate and f is the gamma fraction. As a number, this gives L_γ ≥ 1.79 × 10¹⁷ · f · Ṁ watts, with Ṁ in kg/s. So any ordinary interstellar gas falling onto any of these stars makes it a gamma-ray emitter. The statement covers the whole family of stars from that birth domain, not just one star.

## How it follows from the hypothesis
1. The hypothesis gives a source s in the Milky Way with baryon number below 0, born in a domain whose asymmetry η is below 0.
2. Take any star t with the same origin as s. Its birth domain has η < 0, because it is the domain of s (rewrite with `origin t = origin s`).
3. The `inherit` axiom is an iff. Its right-to-left direction turns η(origin t) < 0 into baryonNumber t < 0, so t is also an antistar.
4. The `annihilation` law, with its `if` resolved by step 3, gives gammaLum t = 2 · f · Ṁ_t · c².
5. With c = 299792458 m/s, 2c² ≈ 1.7975 × 10¹⁷, which is at least 1.79 × 10¹⁷. Since f ≥ 0 and Ṁ_t ≥ 0, multiplying gives 1.79 × 10¹⁷ · f · Ṁ_t ≤ L_γ(t).

## Why the hypothesis is needed
Take a world with one ordinary star (baryon number +1, born in a domain with η = +1) that accretes 1 kg/s. Ordinary matter does not annihilate, so its gamma luminosity is 0. That is not 2 · 1 · 1 · c², so the Result fails. The Result holds only because some star in the galaxy is made of antimatter. Through the two-way inheritance law, that forces every star sharing its birth domain to be made of antimatter too.

```lean
def Result (w : World) : Prop :=
  ∃ s : Fin w.nSrc, w.inMilkyWay s ∧
    ∀ t : Fin w.nSrc, w.origin t = w.origin s →
      (w.gammaLum t = 2 * w.gammaFrac * w.accretion t * lightSpeed ^ 2 ∧
        (179 * 10 ^ 15 : ℝ) * w.gammaFrac * w.accretion t ≤ w.gammaLum t)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The headline says "every star from an antistar's birth domain". Result never says the witness `s` is an antistar or that its domain has η < 0. It only says some source in the Milky Way has the property. The headline also calls each star "a gamma-ray annihilation source", but Result allows accretion Ṁ = 0, which gives L_γ = 0, so such a star is not a source of anything. The English text asserts more than Result.
- **FROM_WILD.** All of the physics comes from the `annihilation` field, which is a modelling assumption: L_γ = 2fṀc² for any star with B < 0. The hypothesis is only used to pick the `if` branch, through the `inherit` iff (another modelling assumption: a star has the sign of its domain's η). After that comes the arithmetic 2c² ≈ 1.7975e17 ≥ 1.79e17. The "whole birth-domain family" part is just the iff read in both directions. The Result restates the model's own annihilation law with the antistar case already selected. Nothing in it rests on antistars existing in a non-trivial way.
- **NOVELTY.** Gamma rays from ordinary interstellar gas annihilating on an antistar (L ∝ Ṁc², with Bondi accretion giving L ~ 3×10³⁵ (M/M☉)² v₆⁻³ erg/s) are the standard premise of the Fermi antistar search itself. That search found 14 candidates and set a limit of N̄/N < 4×10⁻⁵ within 150 pc. The search is in Dupourqué, Tibaldo & von Ballmoos 2021, and the mechanism goes back to Steigman/Cohen-De Rújula-Glashow era work.
- **Verdict:** discard.

Sources:
- [arXiv:2103.10073 (Dupourqué et al. 2021)](https://www.arxiv.org/pdf/2103.10073)
- [Antimatter in the Milky Way (arXiv:2112.15255)](https://arxiv.org/pdf/2112.15255)
- [X-ray signature of antistars in the Galaxy (arXiv:2109.12699)](https://arxiv.org/pdf/2109.12699)
- [Antimatter and antistars in the universe and in the Galaxy (arXiv:1409.5736)](https://arxiv.org/pdf/1409.5736)
- [Antimatter in the Universe: Constraints from Gamma-Ray Astronomy (arXiv:1401.7258)](https://arxiv.org/pdf/1401.7258)
