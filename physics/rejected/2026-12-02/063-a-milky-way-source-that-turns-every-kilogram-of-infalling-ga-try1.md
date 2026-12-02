# A Milky Way source that turns every kilogram of infalling gas into 2fc² joules of gamma rays

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [063-a-milky-way-source-that-turns-every-kilogram-of-infalling-ga-try1.lean](063-a-milky-way-source-that-turns-every-kilogram-of-infalling-ga-try1.lean)

## Result
In every model world where the hypothesis holds, the Milky Way contains a source S with these properties:
1. Its gamma-ray luminosity is exactly L_γ = 2 f Ṁ c². Here f is the gamma-ray fraction, Ṁ is the rate at which ordinary interstellar matter accretes onto S, and c is the speed of light.
2. Any nonzero accretion makes S a gamma-ray source: if Ṁ > 0, then L_γ > 0.

So S converts accreted mass into gamma rays at a fixed efficiency of 2f c² joules per kilogram. That is about 1.8 × 10¹⁷ f J/kg, which is twice the rest energy of the infalling mass.

An ordinary star accreting gas at the same rate gives no annihilation gamma rays at all. This is why the claim can be tested with gamma-ray surveys.

## How it follows from the hypothesis
1. The hypothesis gives a source S inside the galactic radius with negative baryon number. Its birth domain has η < 0, but this argument does not use that fact.
2. The model's annihilation law is L_γ(s) = (if B(s) < 0 then 2 f Ṁ(s) c² else 0). Since B(S) < 0, the "if" takes its first branch, so L_γ(S) = 2 f Ṁ(S) c².
3. The model requires f > 0, and c² > 0 because c = 299792458. If Ṁ(S) > 0, then 2 · f · Ṁ(S) · c² is a product of positive numbers, so L_γ(S) > 0.

## Why the hypothesis is needed
Take a world with one ordinary star (B = +1, born in a domain with η = +1) that accretes 1 kg/s. The annihilation law sets its gamma-ray luminosity to 0. The accretion is positive but no gamma rays come out, so the Result fails.

Without an antimatter source, nothing in the model links accretion to gamma-ray output. The converse does not hold either: a world with only ordinary stars and zero accretion satisfies the Result without the hypothesis. So no `reverse` theorem is given.

```lean
/-- Some source in the Milky Way turns accreted ordinary matter into gamma rays at the
full annihilation efficiency 2 f c², and so lights up in gamma rays whenever it accretes. -/
def Result (w : World) : Prop :=
  ∃ s : Fin w.nSrc, w.inMilkyWay s ∧
    w.gammaLum s = 2 * w.gammaFrac * w.accretion s * lightSpeed ^ 2 ∧
    (0 < w.accretion s → 0 < w.gammaLum s)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English matches `Result`: there is a Milky Way source whose L_γ is exactly 2fṀc², and Ṁ > 0 implies L_γ > 0. The number checks out: 2c² ≈ 1.8×10¹⁷ J/kg. The lines about ordinary stars and "testable with surveys" describe the model, not `Result`, but they are true in the model and don't inflate the claim. This is a borderline YES.
- **From wild: NO.** The proof is just one unfolding. Take the witness s from the hypothesis, use only B(s) < 0, and evaluate the `if` in the model's own `annihilation` field. Then multiply positive numbers using f > 0 and c > 0. Every bit of physics content (L_γ = 2fṀc² on antistars, 0 on ordinary stars) was put into the `World` structure as an axiom. The English admits the wild part, that the birth domain has η < 0, "is not used". The hypothesis only selects which branch of the model's own law applies. `Result` is the annihilation axiom restated for the witness, so it is circular.
- **Novelty: KNOWN.** Ordinary interstellar gas accreting onto an antistar and annihilating into gamma rays is the starting point of the cited paper itself. Dupourqué et al. 2021 combine that accretion signal with Fermi-LAT sensitivity to get 14 candidates and an upper limit of about 2.5 antistars per million stars. The ~70 MeV pion-bump spectral signature comes from the same idea. Dolgov et al. use the same mechanism for antimatter cores. Nothing here is new.
- **Search:** "antistars accretion interstellar matter annihilation gamma-ray luminosity Fermi candidates Dupourque"
- **Verdict:** Not worth keeping. It is an axiom of the model restated as a result, and the physics is already in the source paper.

Sources:
- [arXiv:2103.10073 (Dupourqué, Tibaldo, von Ballmoos 2021)](https://www.arxiv.org/pdf/2103.10073)
- [ar5iv HTML of 2103.10073](https://ar5iv.arxiv.org/html/2103.10073)
- [APS Physics synopsis](https://physics.aps.org/articles/pdf/10.1103/Physics.14.s50)
- [Science News: Stars made of antimatter could lurk in the Milky Way](https://www.sciencenews.org/article/antimatter-stars-antistars-milky-way-galaxy-space-astronomy/amp)
- [arXiv:2106.11203 (antimatter cores in mirror neutron stars)](https://arxiv.org/pdf/2106.11203)
- [arXiv:1401.7258 (Antimatter constraints from gamma-ray astronomy)](https://arxiv.org/pdf/1401.7258)
