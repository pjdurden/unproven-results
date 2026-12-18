# An antistar in the Milky Way turns accreted matter into gamma rays at about 1.7 × 10^17 J/kg

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [063-an-antistar-in-the-milky-way-turns-accreted-matter-into-gamm-try1.lean](063-an-antistar-in-the-milky-way-turns-accreted-matter-into-gamm-try1.lean)

## Result
Some source inside the Milky Way has a gamma-ray luminosity fixed exactly by its accretion rate: L_γ = 2 f Ṁ c². If that source accretes any interstellar gas, its gamma-ray output is more than 1.7 × 10^17 · f watts for each kg/s of infall. That is about 2c² per kilogram for each unit of gamma fraction f, roughly 300 times the energy hydrogen fusion releases per kilogram. One such star is enough to make a steady gamma-ray point source, which is what the Fermi antistar searches look for.

## How it follows from the hypothesis
1. The hypothesis gives a source s with ‖pos s‖ ≤ galRadius and baryonNumber s < 0.
2. In the model's annihilation law the condition `baryonNumber s < 0` is true, so the law reduces to gammaLum s = 2 · gammaFrac · accretion s · c². This is the first part of the Result.
3. Assume accretion s > 0. Since gammaFrac > 0, the product gammaFrac · accretion s is positive.
4. Numerically, 2c² = 2 · 299792458² ≈ 1.797 × 10^17, which is more than 1.7 × 10^17.
5. Multiply step 4 by the positive quantity from step 3. This gives 1.7 × 10^17 · f · Ṁ < 2 f Ṁ c² = L_γ.

## Why the hypothesis is needed
In the model an ordinary star has no annihilation, so its gamma-ray luminosity is zero whatever it accretes. Take a world with one ordinary star at the galactic centre, born in a matter domain and accreting 1 kg/s. Its only galactic source has L_γ = 0, not 2c². So the Result fails there, and only a galactic star of antimatter can make it true.

```lean
/-- Some Milky Way source converts accreted matter into gamma rays by the annihilation law,
and if it accretes at all it outshines 1.7e17 · f watts per kg/s of infall. -/
def Result (w : World) : Prop :=
  ∃ s : Fin w.nSrc, w.inMilkyWay s ∧
    w.gammaLum s = 2 * w.gammaFrac * w.accretion s * lightSpeed ^ 2 ∧
    (0 < w.accretion s → 1.7e17 * w.gammaFrac * w.accretion s < w.gammaLum s)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails.** The headline says "an antistar", but Result never says the source has baryonNumber < 0. It only asks for some galactic source whose gammaLum equals 2·f·Ṁ·c², plus an implication that applies only when Ṁ > 0. Any ordinary star with accretion 0 satisfies this, because 0 = 2f·0·c² and the implication holds vacuously. That includes `plainWorld` exactly as written. So the claim "only a galactic star of antimatter can make it true" is false. The counterexample needed Ṁ = 1 kg/s, which doesn't rule this case out. The English also goes beyond Result. "One such star is enough to make a steady gamma-ray point source" is a claim about detectability that the Lean statement never makes. The comparison with hydrogen fusion (about 280–300×) is outside the theorem too.
- **FROM_WILD fails.** The hypothesis does only one thing here: it picks the `if` branch of the `annihilation` field, which is a modelling assumption built into the structure. The rest is the arithmetic fact 2c² ≈ 1.797e17 > 1.7e17. Whether a Big Bang antimatter domain survived (η < 0) plays no part, and neither does patchy baryogenesis. The wild content of the hypothesis is never used. Result is also true without the hypothesis in any world with a non-accreting galactic source.
- **NOVELTY is KNOWN.** Matter–antimatter annihilation releases 2Mc² of energy for an accreted mass M with equal antimatter. Accretion-driven annihilation luminosity, with Bondi-Hoyle accretion and a p–p̄ gamma spectrum peaking near 70 MeV, is the model Dupourqué, Tibaldo & von Ballmoos (2021) used for antistars. They found 14 candidates in 4FGL-DR2 and set an upper limit on the antistar fraction. Search used: "antistars Fermi LAT accretion annihilation gamma-ray luminosity Dupourque 2021".
- **Verdict: not worth keeping.** It restates a model axiom plus the value of c², and both the headline and the necessity argument overclaim.

Sources:
- [arXiv:2103.10073](https://arxiv.org/abs/2103.10073)
- [ICRC 2021 proceedings, PoS 395/613](https://pos.sissa.it/395/613)
- [APS Physics synopsis](https://physics.aps.org/articles/pdf/10.1103/Physics.14.s50)
- [Physics World](https://physicsworld.com/?p=94541)
