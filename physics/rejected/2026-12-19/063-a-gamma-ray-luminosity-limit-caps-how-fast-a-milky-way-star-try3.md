# A gamma-ray luminosity limit caps how fast a Milky Way star from an antimatter domain can accrete

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [063-a-gamma-ray-luminosity-limit-caps-how-fast-a-milky-way-star-try3.lean](063-a-gamma-ray-luminosity-limit-caps-how-fast-a-milky-way-star-try3.lean)

## Result
Suppose a gamma-ray survey shows that the combined annihilation gamma-ray luminosity of all Milky Way sources is at most L watts. Then some Milky Way source was born in a primordial domain with η < 0, and that source accretes ordinary interstellar matter at a rate of at most

  Ṁ ≤ L / (2 f c²)

Here f is the fraction of annihilation energy that comes out as gamma rays. Any null result or upper limit from a gamma-ray survey therefore becomes an upper limit on how fast a surviving antimatter-domain star can take in ordinary gas. Such a star has to sit in a gas-starved region, and the tighter the survey limit, the emptier that region must be. With no antistar, a gamma-ray limit tells you nothing about stellar accretion.

## How it follows from the hypothesis
1. Every source's annihilation luminosity is nonnegative. It is either 0 (an ordinary star) or 2·f·Ṁ·c², and each factor in that product is nonnegative (f > 0, Ṁ ≥ 0, c² ≥ 0).
2. So the luminosity of any one Milky Way source is at most the total luminosity of all Milky Way sources, because every other term in the sum is nonnegative.
3. The hypothesis gives a Milky Way source s with negative baryon number, born in a domain with η < 0. This is the source we report.
4. Because its baryon number is negative, the annihilation law applies: L_γ(s) = 2·f·Ṁ(s)·c².
5. Steps 2 and 4 give 2·f·c²·Ṁ(s) ≤ (total Milky Way luminosity) ≤ L.
6. Since 2·f·c² > 0, dividing through gives Ṁ(s) ≤ L/(2 f c²).

## Why the hypothesis is needed
In `plainWorld` the only primordial domain has η = 1 > 0, so no source comes from an antimatter domain. Result then fails even for the weakest possible limit, L equal to the actual total luminosity. The η < 0 birth domain is the hypothesis's claim that antimatter regions survived the Big Bang. A luminosity limit turns into an accretion limit only because the hypothesis supplies an antistar, and only antistars have the annihilation term.

```lean
open Classical in
/-- Total annihilation gamma-ray luminosity (W) of the sources inside the Milky Way. -/
def mwLum (w : World) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s => w.inMilkyWay s), w.gammaLum s

/-- Any upper limit L on the Milky Way's annihilation gamma-ray luminosity forces a Milky Way
source born in an antimatter domain (η < 0) whose accretion of ordinary matter is at most
L / (2 f c²). -/
def Result (w : World) : Prop :=
  ∀ L : ℝ, mwLum w ≤ L →
    ∃ s, w.inMilkyWay s ∧ w.eta (w.origin s) < 0 ∧
      w.accretion s ≤ L / (2 * w.gammaFrac * lightSpeed ^ 2)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The core statement agrees with Result. For any L ≥ mwLum, some Milky Way source has η(origin) < 0 and accretion ≤ L/(2fc²). The English then claims more than Result does:
  - "Such a star has to sit in a gas-starved region." Result says nothing about gas density or environment. Accretion is a free parameter of the model and is not linked to the ISM.
  - "With no antistar, a gamma-ray limit tells you nothing about stellar accretion." That is a claim about worlds where the hypothesis fails, and Result does not state it.
  - In "Why the hypothesis is needed", calling L = mwLum "the weakest possible limit" is backwards. It is the strongest limit Result allows. Larger L is weaker.
  - Result never uses baryonNumber < 0. It switches to η < 0, which the `inherit` field makes equivalent anyway.
  - Under the "if unsure, answer NO" rule, these additions make it NO.
- **FROM_WILD.** Result is the hypothesis's existential witness plus a one-line rearrangement of the modelling axiom `annihilation` (L_γ = 2fṀc²), using the fact that a sum of nonnegative terms bounds each term. The wild content, that antistars exist, only supplies the witness s. The bound itself comes entirely from the structure fields (`annihilation`, `accretion_nonneg`, `gammaFrac_mem`). So Result is roughly "Hypothesis ∧ (modelling axiom solved for Ṁ)". The hypothesis is used in an instantiated, decorative way. Also, the conclusion's "η < 0" is copied straight from the hypothesis, with a redundant conjunct the `inherit` field already implies.
- **Physics.** Given an assumed annihilation law, turning a gamma-ray limit into an accretion limit is a textbook inversion. It has no physical content beyond L = f·2Ṁc², which is itself put in by hand. With accretion = 0 (as in antiWorld), Result holds vacuously for every L ≥ 0, which shows it does not constrain any environment.
- **NOVELTY.**
  - Fetched https://arxiv.org/abs/2103.10073 (Dupourque et al. 2021). It sets antistar limits as a function of antistar mass, velocity and surrounding matter density, using gamma rays from baryon–antibaryon annihilation. That is the same chain: accreted ISM → annihilation luminosity → observational bound.
  - The step L_γ ∝ Ṁc² for antistars accreting ordinary matter is standard in the antistar literature (Bambi & Dolgov; Dupourque et al.; the source cited in the hypothesis itself, https://arxiv.org/abs/2304.04623).
  - The inverse direction, from a luminosity limit to an accretion limit, is trivial and implicit there.
- **Verdict:** not worth keeping.
