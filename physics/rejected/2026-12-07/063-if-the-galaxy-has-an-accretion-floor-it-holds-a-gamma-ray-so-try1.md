# If the galaxy has an accretion floor, it holds a gamma-ray source at least 2·f·Ṁ·c² bright

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [063-if-the-galaxy-has-an-accretion-floor-it-holds-a-gamma-ray-so-try1.lean](063-if-the-galaxy-has-an-accretion-floor-it-holds-a-gamma-ray-so-try1.lean)

## Result
Let m be any lower bound on the rate at which interstellar matter falls onto the stars of the Milky Way. Then some source inside the Milky Way has an annihilation gamma-ray luminosity of at least 2·f·m·c². Here f is the gamma fraction and c is the speed of light. So if every star in the galaxy accretes at even a tiny positive rate, the Milky Way cannot be dark in annihilation gamma rays. One source must shine with at least the full rest-mass power of twice that accretion rate, times f. For m = 10⁻¹⁵ kg/s and f = 1/2 this is about 9·10¹ W. The bound grows linearly with m.

## How it follows from the hypothesis
1. The hypothesis gives a source s inside the Milky Way with negative baryon number, so s is an antistar.
2. Because s is in the Milky Way, the accretion floor applies to it: m ≤ Ṁ(s).
3. The model's annihilation law, with baryon number below zero, gives L_γ(s) = 2·f·Ṁ(s)·c².
4. Since f > 0, multiplying step 2 by 2f keeps the inequality in the same direction. Multiplying again by c² ≥ 0 gives 2·f·m·c² ≤ 2·f·Ṁ(s)·c² = L_γ(s).
5. So s is the required source.

## Why the hypothesis is needed
In the model, ordinary stars have no annihilation luminosity. Take a galaxy with one ordinary star, born in a matter domain and accreting 1 kg/s. It meets the floor m = 1, but every source has L_γ = 0, which is less than 2·c². With no antistar in the galaxy, the result fails.

```lean
/-- For every accretion floor `m` obeyed by all Milky Way sources, some Milky Way source
has annihilation gamma luminosity at least `2 f m c²`. -/
def Result (w : World) : Prop :=
  ∀ m : ℝ, (∀ s, w.inMilkyWay s → m ≤ w.accretion s) →
    ∃ s, w.inMilkyWay s ∧ 2 * w.gammaFrac * m * lightSpeed ^ 2 ≤ w.gammaLum s
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** The English says what `Result` says: for every m that bounds the accretion of all Milky Way sources from below, some Milky Way source has L_γ ≥ 2·f·m·c². The worked number checks out: 2 × 0.5 × 10⁻¹⁵ kg/s × (2.998×10⁸ m/s)² ≈ 90 W, so "about 9·10¹ W" is right. Two small problems, neither fatal:
- "The Milky Way cannot be dark in annihilation gamma rays" is commentary, not something the theorem says.
- The statement is empty for m ≤ 0, because gammaLum ≥ 0 anyway. Only m > 0 has content, and the English treats m as positive.

**From the wild part: no.** The only physics is the modelling axiom `annihilation`, L_γ = 2·f·Ṁ·c² whenever baryonNumber < 0. The hypothesis only supplies one antistar s inside the galaxy. After that, the proof is:
1. Specialise the accretion floor to s.
2. Rewrite with the axiom.
3. Multiply the inequality by 2f > 0 and by c².

So the hypothesis is used only to pick out a single source. Nothing about patchy baryogenesis or surviving antimatter domains is used: the conjunct η(origin s) < 0 is never needed, and `inherit` plays no part. The result reduces to "an antistar that accretes ordinary matter annihilates it", which is built into the model by definition. The "why the hypothesis is needed" counterexample only shows that the existence statement is not trivially true. It does not show the result depends on anything wild. In short, this is the hypothesis combined with an assumed axiom: a restatement or special case, not a consequence.

**Novelty: known.** Gamma-ray emission from antistars powered by accretion of interstellar gas is the standard assumption behind the existing observational limits:
- Dupourqué, Tibaldo & von Ballmoos (2021) search Fermi 4FGL-DR2 for point sources with annihilation spectra and find 14 candidates. Their limits depend on how much matter surrounds the antistar.
- Earlier work uses Bondi–Hoyle accretion onto antistar surfaces, giving L ∝ (M/M_⊙)² v⁻³.
- Another paper gives L = 8πR²v·n_p, with photons mainly from π⁰ production.

The linear form L_γ = f·2Ṁc² is the textbook energy budget that all of these refine. Nothing new is derived here.

Searches: one web search on antistar accretion luminosity and the Bondi/Fermi constraints, plus a fetch of the arXiv 2103.10073 abstract. That abstract only mentions dependence on "surrounding matter density" and gives no explicit Ṁc² formula. The formulas above come from the cited papers.

**Verdict:** not worth keeping. It is true by construction and adds no physics.

Sources:
- [arXiv:2103.10073, Dupourqué et al. 2021](https://arxiv.org/abs/2103.10073)
- [APS Physics summary](https://physics.aps.org/articles/pdf/10.1103/Physics.14.s50)
- [arXiv:2205.14644, Anti-stars in the Milky Way and primordial black holes](https://arxiv.org/pdf/2205.14644)
- [arXiv:1808.08961, Where do the AMS-02 anti-helium events come from?](https://arxiv.org/pdf/1808.08961)
- [arXiv:1401.7258, Antimatter in the Universe: Constraints from Gamma-Ray Astronomy](https://arxiv.org/pdf/1401.7258)
- [arXiv:astro-ph/0007180](https://arxiv.org/abs/astro-ph/0007180)
