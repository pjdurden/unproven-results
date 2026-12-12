# An antistar in the Milky Way shines in gamma rays at exactly the full annihilation rate of the matter it accretes

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [063-an-antistar-in-the-milky-way-shines-in-gamma-rays-at-exactly-try1.lean](063-an-antistar-in-the-milky-way-shines-in-gamma-rays-at-exactly-try1.lean)

## Result
Some source inside the Milky Way has a gamma-ray luminosity of exactly L_γ = 2 f Ṁ c². Here Ṁ is the rate at which it accretes ordinary interstellar matter and f is the fraction of annihilation energy that comes out as gamma rays. So if that source accretes anything at all (Ṁ > 0), it is a gamma-ray source with strictly positive luminosity. For example, Ṁ = 10⁻¹⁰ kg/s with f = 1 gives about 1.8 × 10⁷ W. Surveys such as Fermi search for exactly this gamma-ray signature.

## How it follows from the hypothesis
1. The hypothesis gives a source s inside the Milky Way with negative baryon number. That means s is made of antibaryons.
2. The model's annihilation law says gammaLum s = if baryonNumber s < 0 then 2 f Ṁ c² else 0. The baryon number of s is negative, so the first branch applies and gammaLum s = 2 f Ṁ c² exactly.
3. If Ṁ > 0, then 2 f Ṁ c² is a product of strictly positive factors: 2, f > 0 (from gammaFrac_mem), Ṁ, and c² > 0 because c = 299792458. So the luminosity is strictly positive.

## Why the hypothesis is needed
Take an ordinary star (baryon number +1) that accretes 1 kg/s. Matter falling onto matter does not annihilate, so the model sets its gamma luminosity to 0. But 2 · 1 · 1 · c² ≠ 0, so no source in that world satisfies the Result. The full-rate annihilation signature can only come from a star made of antimatter, and the hypothesis is what places one inside the Milky Way.

```lean
/-- Some Milky Way source shines in annihilation gamma rays at exactly 2 f Ṁ c²,
and is a genuinely luminous gamma source whenever it accretes anything. -/
def Result (w : World) : Prop :=
  ∃ s : Fin w.nSrc, w.inMilkyWay s ∧
    w.gammaLum s = 2 * w.gammaFrac * w.accretion s * lightSpeed ^ 2 ∧
    (0 < w.accretion s → 0 < w.gammaLum s)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English headline says "An antistar in the Milky Way shines…". Result never says the source is an antistar. It only asks for some Milky Way source s with gammaLum s = 2fṀc² and (Ṁ>0 → gammaLum s>0). Nothing in Result requires baryonNumber s < 0. The English also adds "Surveys such as Fermi search for exactly this", which Result does not contain. The "Why the hypothesis is needed" section is false. In `plainWorld`, which has an ordinary star and Ṁ = 0, gammaLum = 0 = 2·1·0·c², and the implication holds trivially. So Result is true in a world where Hypothesis fails, and the counterexample only works because it quietly sets Ṁ = 1 kg/s.
- **FROM_WILD:** The proof takes `baryonNumber s < 0` from the hypothesis and puts it into the `if` in the structure's own `annihilation` field. That field already *defines* gammaLum as 2fṀc² for antibaryonic sources. The positivity part is basic arithmetic using gammaFrac_mem and c > 0. The wild part of the hypothesis, the surviving primordial antimatter domain (`eta (origin s) < 0`), is never used. So this is a modelling assumption read back out after one trivial instantiation. Besides that, any world where every Milky Way source has Ṁ = 0 satisfies Result whether or not it has antistars.
- **NOVELTY:** Searching for gamma rays from antistars accreting interstellar matter turns up standard material. Antistars accreting ISM and annihilating, with a gamma signal peaking near 70 MeV, is exactly the signature Dupourqué, Tibaldo & von Ballmoos (2021) looked for in the Fermi-LAT 4FGL-DR2 catalogue, where they found 14 candidates. Earlier work gives a Bondi–Hoyle accretion luminosity scaling, about 3×10³⁵ (M/M☉)² v₆⁻³. "L = f·2Ṁc²" is just E = mc² applied to the annihilating pair and adds nothing physically.
- **Verdict:** Not worth keeping. It is tautological given the model, the hypothesis is used decoratively, the English overclaims, and the content is already known.
- Sources: [arXiv:2103.10073](https://arxiv.org/abs/2103.10073), [APS Physics synopsis](https://physics.aps.org/articles/pdf/10.1103/Physics.14.s50), [HEASARC HEAPOW](https://heasarc.gsfc.nasa.gov/docs/objects/heapow/archive/stars/antistars_fermi.html), [PoS 395/613](https://pos.sissa.it/395/613), [arXiv:1401.7258](https://arxiv.org/pdf/1401.7258)
