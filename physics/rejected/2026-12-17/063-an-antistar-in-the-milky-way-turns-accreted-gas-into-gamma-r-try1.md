# An antistar in the Milky Way turns accreted gas into gamma rays at more than 1.7×10^17·f W per kg/s, so a gamma-dark antistar must accrete nothing

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [063-an-antistar-in-the-milky-way-turns-accreted-gas-into-gamma-r-try1.lean](063-an-antistar-in-the-milky-way-turns-accreted-gas-into-gamma-r-try1.lean)

## Result
Suppose the Milky Way contains an antistar. Then some source inside the Galaxy has both of these properties:

1. Its gamma-ray luminosity is at least `1.7×10^17 · f · Ṁ` watts. Here `Ṁ` is the rate (kg/s) at which it accretes ordinary interstellar matter, and `f` is the fraction of annihilation energy that comes out as gamma rays.
2. If its gamma-ray luminosity is zero, its accretion rate is exactly zero.

So every kilogram per second of ordinary gas falling onto the source becomes more than 10^17·f watts of gamma rays. A candidate with no annihilation glow cannot be accreting anything. Gamma-ray surveys use this reasoning to bound antistars, and here it follows from the existence claim itself.

## How it follows from the hypothesis
1. The hypothesis gives a source `s` inside the Milky Way with negative baryon number.
2. Because the baryon number is negative, the annihilation law in `World` uses its antimatter case for `s`: `L_γ = 2 f Ṁ c²`.
3. Numerically, `2c² = 2 × 299792458² ≈ 1.7975×10^17`, which is at least `1.7×10^17`. Since `f > 0` and `Ṁ ≥ 0`, the product `f·Ṁ` is non-negative. Multiplying the bound by `f·Ṁ` gives `1.7×10^17 · f · Ṁ ≤ 2 f Ṁ c² = L_γ`.
4. If `L_γ = 0`, then `(2 f c²) · Ṁ = 0`. Since `f > 0` and `c² > 0`, the factor `2 f c²` is positive, so `Ṁ = 0`.

## Why the hypothesis is needed
On an ordinary star the annihilation law gives `L_γ = 0` whatever the accretion rate. Take a world with one ordinary star that accretes 1 kg/s. Its gamma luminosity is 0, so part 2 of the result fails: the luminosity is zero but the accretion rate is not. The link between accretion and gamma rays exists only because the source is made of antimatter, which is exactly what the hypothesis claims.

```lean
/-- Some Milky Way source converts accreted ordinary matter into gamma rays at
more than 1.7e17 · f watts per kg/s, and if it is gamma-dark it accretes nothing. -/
def Result (w : World) : Prop :=
  ∃ s : Fin w.nSrc, w.inMilkyWay s ∧
    (1.7e17 : ℝ) * w.gammaFrac * w.accretion s ≤ w.gammaLum s ∧
    (w.gammaLum s = 0 → w.accretion s = 0)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**MATCH.** The English overclaims in two places.
1. The title says the rate is "more than 1.7×10^17·f W per kg/s", but Result only proves `1.7e17·f·Ṁ ≤ L_γ`, which is a non-strict bound. When Ṁ = 0 both sides are 0, so "more than" is false in that case. The body switches to "at least", so the text contradicts itself.
2. The English says "an antistar in the Milky Way" has these properties. Result only says "some source" inside the galaxy does, and never says that source has negative baryon number or comes from an antimatter domain. The English promises more than Result proves.

**FROM_WILD.** All of the physical content sits in the `World` field `annihilation`: `gammaLum s = if baryonNumber s < 0 then 2·f·Ṁ·c² else 0`. The hypothesis only selects the `if` branch. After that the proof is the numerical fact 2c² ≈ 1.798×10^17 ≥ 1.7×10^17 plus the positivity of f and c². The wild part of the claim, that antimatter domains survived baryogenesis (`eta (origin s) < 0`), is never used. `inherit` makes it redundant with the baryon-sign condition anyway. The "why the hypothesis is needed" argument only shows that the `else 0` branch of the same assumption differs. That separation is built into the model, not something derived. In short, Result is the modelling assumption restated as E = mc² for annihilating 2Ṁ of mass, with "gamma-dark ⇒ no accretion" as a trivial corollary. The hypothesis is used only to pick the branch.

**NOVELTY.** The physics is already standard. Accretion of interstellar matter onto an antistar's surface, followed by annihilation, is exactly the gamma-ray signal Dupourqué et al. (2021) used to rank 14 Fermi 4FGL candidates and set limits. Earlier work also gives Bondi–Hoyle accretion-annihilation luminosities: von Ballmoos (2014), and Bambi & Dolgov / Sakharov-type analyses on whether antistars can be ruled out. My one search didn't turn up the exact "2Ṁc²" written out, but it is the trivial annihilation-energy bound (each accreted baryon releases about 2mc²), so I'm calling it KNOWN.

Verdict: don't keep it. The English overstates Result, and Result only restates a modelling axiom.

Sources:
- [Dupourqué et al. 2021, arXiv:2103.10073](https://www.arxiv.org/pdf/2103.10073)
- [Antimatter in the Universe: Constraints from Gamma-Ray Astronomy, arXiv:1401.7258](https://arxiv.org/pdf/1401.7258)
- [Can we really rule out the existence of antistars?, astro-ph/0007180](https://arxiv.org/abs/astro-ph/0007180)
- [Where do the AMS-02 anti-helium events come from?, arXiv:1808.08961](https://arxiv.org/pdf/1808.08961)
- [Antimatter in the Milky Way, arXiv:2112.15255](https://arxiv.org/pdf/2112.15255)
- [APS Physics synopsis](https://physics.aps.org/articles/pdf/10.1103/Physics.14.s50)
- [arXiv:2106.11203](https://arxiv.org/abs/2106.11203v1)
