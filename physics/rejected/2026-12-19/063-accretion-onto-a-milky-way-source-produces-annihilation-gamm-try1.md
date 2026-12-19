# Accretion onto a Milky Way source produces annihilation gamma rays at the rate 2 f Ṁ c²

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [063-accretion-onto-a-milky-way-source-produces-annihilation-gamm-try1.lean](063-accretion-onto-a-milky-way-source-produces-annihilation-gamm-try1.lean)

## Result
Some source inside the Milky Way satisfies both of these:

1. Its gamma-ray luminosity is exactly the full annihilation yield of the ordinary matter it accretes: L_γ = 2 · f · Ṁ · c². Here f is the gamma-ray fraction, Ṁ is the accretion rate and c is the speed of light.
2. As a result, if any interstellar matter at all falls onto it (Ṁ > 0), it must shine in gamma rays (L_γ > 0). For example, accreting just 1 kg/s gives L_γ = 2f(299792458)² W, which is about 1.8 × 10¹⁷ · f W.

So the galaxy must contain a source whose gamma-ray output is fixed by its accretion rate and switches on whenever it accretes. An ordinary star does not have to behave like this.

## How it follows from the hypothesis
1. The Hypothesis gives a source s in the Milky Way with net baryon number below zero. The Lean proof does not use the extra fact that its birth domain has η < 0.
2. The `annihilation` law of the world says gammaLum s equals `if baryonNumber s < 0 then 2 · gammaFrac · accretion s · c² else 0`. Since baryonNumber s < 0, the `if` takes its first branch, which gives part 1.
3. For part 2, suppose accretion s > 0. We know gammaFrac > 0 from `gammaFrac_mem`, and c² > 0 because c = 299792458 > 0. A product of positive numbers is positive, so 2 · gammaFrac · accretion s · c² > 0. By step 2, gammaLum s > 0.

## Why the hypothesis is needed
Take a world with a single ordinary star (baryon number +1, born in a matter domain) at the galactic centre, accreting 1 kg/s. For an ordinary star the annihilation law forces gammaLum = 0. That star accretes but gives off no gamma rays, so part 2 fails, and it is the only source. This world satisfies every modelling assumption but not the Result. It is the converse direction that does not hold: an ordinary star with zero accretion satisfies the Result trivially, so the Result alone does not imply that an antistar exists.

```lean
/-- Some Milky Way source radiates the full annihilation yield of what it accretes,
L_γ = 2 f Ṁ c², and so it is necessarily a gamma-ray source whenever it accretes. -/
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
- **Match.** The English says what Result says: some source in the Milky Way has L_γ = 2fṀc², and Ṁ > 0 implies L_γ > 0. The 1 kg/s example is right: 2·(2.998×10⁸)² ≈ 1.8×10¹⁷. The words "the ordinary matter it accretes" and "an ordinary star does not have to behave like this" add some reading of the model, but they don't claim anything Result lacks.
- **Not from the wild part.** Result is just the `annihilation` field read off for a source with `baryonNumber s < 0`, plus the fact that a product of positive numbers is positive. The physics, that an antistar shines at 2fṀc², is written into the World structure as an assumption. It is not derived from anything. The hypothesis only supplies a witness with a negative sign, which picks the first branch of the `if`. The "η < 0 birth domain" part, which is what makes the claim wild (antimatter surviving the Big Bang), is never used, as the proof itself admits. So Result restates a modelling assumption for one instance. The note "Why the hypothesis is needed" doesn't change this. It only shows that you need *some* source on the antimatter branch of the definition.
- **Novelty.** The idea that an antistar in the ISM accretes matter and gives off annihilation gamma rays, with L_γ ∝ Ṁc², is the basic premise of the cited paper. Dupourqué, Tibaldo & von Ballmoos (PRD 103, 083016, 2021) use Bondy-Hoyle accretion with p–p̄ annihilation to turn Fermi-LAT source fluxes into antistar limits. The idea is older than that paper too: annihilation luminosity as the signature of antimatter stars goes back to the 1960s–70s.
- Searches: "antistars gamma-ray luminosity accretion annihilation Dupourque Fermi 2021". Sources: [arXiv:2103.10073](https://arxiv.org/abs/2103.10073), [APS Physics summary](https://physics.aps.org/articles/pdf/10.1103/Physics.14.s50), [NASA HEASARC HEAPOW](https://heasarc.gsfc.nasa.gov/docs/objects/heapow/archive/stars/antistars_fermi.html), [Scientific American](https://www.scientificamerican.com/article/stars-made-of-antimatter-might-be-lurking-in-the-universe/).
- **Verdict.** Discard. Result is an assumption unpacked one step, and it carries no new physics.
