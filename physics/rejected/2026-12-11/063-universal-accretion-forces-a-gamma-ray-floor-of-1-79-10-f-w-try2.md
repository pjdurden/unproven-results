# Universal accretion forces a gamma-ray floor of 1.79×10¹⁷·f W per kg/s on the Milky Way

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [063-universal-accretion-forces-a-gamma-ray-floor-of-1-79-10-f-w-try2.lean](063-universal-accretion-forces-a-gamma-ray-floor-of-1-79-10-f-w-try2.lean)

## Result
Suppose every Milky Way source accretes ordinary interstellar matter at a rate of at least Ṁ_min > 0 kg/s. Then the total annihilation gamma-ray luminosity of the Milky Way's sources is at least 1.79×10¹⁷ · f · Ṁ_min watts, where f is the gamma-ray fraction. If every star accretes, the galaxy cannot be dark in gamma rays. Read the other way, a galaxy-wide gamma-ray upper limit combined with any accretion floor puts a direct bound on the existence of antistars.

## How it follows from the hypothesis
1. The hypothesis gives a source s inside the Milky Way that was born in a domain with η < 0.
2. The model's baryon-number inheritance (`inherit`) turns η < 0 into baryonNumber s < 0. So s really is made of antibaryons.
3. By the annihilation law, s has gamma luminosity L_s = 2 f Ṁ_s c².
4. Every source has nonnegative gamma luminosity: an antistar's is 2 f Ṁ c² ≥ 0 because f > 0 and Ṁ ≥ 0, and an ordinary star's is 0. So the galaxy's total is at least the single term L_s.
5. The accretion floor gives Ṁ_s ≥ Ṁ_min, so L_s ≥ 2 f Ṁ_min c².
6. Numerically, 2c² = 2·(299792458)² ≈ 1.7975×10¹⁷ ≥ 1.79×10¹⁷ J/kg. Putting steps 3 to 6 together gives the bound.

## Why the hypothesis is needed
Take a galaxy with a single ordinary star born in a matter domain, accreting 1 kg/s, with f = 1. The accretion floor holds with Ṁ_min = 1, but nothing annihilates. The total gamma luminosity is 0, which is less than 1.79×10¹⁷ W, so Result fails. The bound exists only because some Milky Way star is made of antimatter.

```lean
/-- The Milky Way sources, as a finite set. -/
def mwSet (w : World) : Finset (Fin w.nSrc) :=
  Finset.univ.filter (fun s => ‖w.pos s‖ ≤ w.galRadius)

/-- Total annihilation gamma-ray luminosity of all Milky Way sources (W). -/
def totalGamma (w : World) : ℝ := ∑ s ∈ mwSet w, w.gammaLum s

/-- If every Milky Way source accretes at least `m > 0` kg/s, the galaxy's total
annihilation gamma luminosity is at least `1.79e17 · f · m` watts. -/
def Result (w : World) : Prop :=
  ∀ m : ℝ, 0 < m → (∀ s, w.inMilkyWay s → m ≤ w.accretion s) →
    (1.79e17 : ℝ) * w.gammaFrac * m ≤ totalGamma w
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH: NO.** The core sentence matches Result: if every Milky Way source accretes at least Ṁ_min > 0, the total luminosity is at least 1.79e17·f·Ṁ_min. But the English says more than Result does:
- The title, "Universal accretion forces a gamma-ray floor", and the line "If every star accretes, the galaxy cannot be dark in gamma rays" both say accretion alone is enough. That is false. The English's own counterexample (one ordinary star accreting 1 kg/s, total luminosity 0) refutes it. The bound needs an antistar in the Milky Way.
- "Puts a direct bound on the existence of antistars" is interpretation. Nothing in Result says it.

**FROM_WILD: NO.**
- The bound is just the `annihilation` field, L = 2fṀc², applied to one antistar. Add the fact that luminosities are non-negative, and that 2c² ≈ 1.7975e17 ≥ 1.79e17.
- The hypothesis only supplies one instance s with baryonNumber s < 0. That fact goes straight into an assumption the modeller wrote in by hand.
- The "wild" part, primordial domains with η < 0, does no work. `inherit` makes it redundant, since the hypothesis already says baryonNumber s < 0 directly.
- Physically, this restates "matter falling onto antimatter annihilates and releases 2Ṁc²". That is the premise behind every search for antistars, not a consequence of them existing.
- The floor also comes from a single star, not the galaxy. Calling it a galaxy-wide total adds nothing.

**NOVELTY: KNOWN.** Antistar gamma luminosity from Bondi accretion and annihilation, L_γ ∝ Ṁc², is the standard calculation. It goes back to Steigman (1976) and is the basis of the Fermi-LAT limits:
- Dupourqué et al. 2021 combined accretion modelling with 14 Fermi candidates to get an upper limit of 2.5 antistars per million normal stars.
- Bambi & Dolgov and others give L_γ ~ 3·10³⁵ (M/M☉)² v₆⁻³ erg/s, with Bondi accretion of about 1.8e11 g/s.

Searched: "antistar gamma-ray luminosity accretion annihilation Bondi Dupourque Fermi constraints".

Verdict: not worth keeping. It is a trivial unpacking of a modelling assumption, and the English headline overstates it.

Sources:
- [Dupourqué et al. 2021, arXiv:2103.10073](https://www.arxiv.org/pdf/2103.10073)
- [Physics synopsis](https://physics.aps.org/articles/pdf/10.1103/Physics.14.s50)
- [Anti-stars in the Milky Way and PBHs, arXiv:2205.14644](https://arxiv.org/pdf/2205.14644)
- [Antimatter in the Milky Way, arXiv:2112.15255](https://arxiv.org/pdf/2112.15255)
- [X-ray signature of antistars, arXiv:2109.12699](https://arxiv.org/pdf/2109.12699)
- [Antimatter constraints from gamma-ray astronomy, arXiv:1401.7258](https://arxiv.org/pdf/1401.7258)
- [Where do the AMS-02 anti-helium events come from?, arXiv:1808.08961](https://arxiv.org/pdf/1808.08961)
