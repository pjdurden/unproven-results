# An accretion floor forces a minimum gamma-ray glow from the Milky Way

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [063-an-accretion-floor-forces-a-minimum-gamma-ray-glow-from-the-try3.lean](063-an-accretion-floor-forces-a-minimum-gamma-ray-glow-from-the-try3.lean)

## Result
Suppose every source in the Milky Way accretes interstellar matter at a rate of at least a (kg/s). Then the Milky Way's sources together emit at least 2·f·a·c² of annihilation gamma rays, where f is the fraction of annihilation energy released as gamma rays.

So the claim that an antistar exists becomes a gamma-ray flux floor that can be tested. Every real star sits in the interstellar medium and accretes some of it (Bondi accretion), so a has a positive physical lower bound. The galaxy therefore cannot be dark in gamma rays. A Fermi-LAT non-detection then puts a direct upper bound on any accretion floor.

## How it follows from the hypothesis
1. Every source's annihilation luminosity is non-negative. On an ordinary star it is 0. On an antistar it is 2·f·Ṁ·c², with f > 0 and Ṁ ≥ 0.
2. The hypothesis gives a source s inside the Milky Way whose baryon number is below 0, so s is an antistar.
3. Because s is an antistar, the annihilation law gives exactly L_γ(s) = 2·f·Ṁ(s)·c².
4. By step 1, the sum over all Milky Way sources is at least the single term for s.
5. The accretion floor gives Ṁ(s) ≥ a. Multiplying by 2f ≥ 0 and c² ≥ 0 gives 2·f·a·c² ≤ L_γ(s) ≤ L_γ,total.

## Why the hypothesis is needed
Take a world with one ordinary star at the galactic centre that accretes 1 kg/s. Matter falling onto matter does not annihilate, so the star's gamma luminosity is 0. With a = 1 the bound would require 2c² ≤ 0, which is false. The floor exists only because an antistar is present.

```lean
/-- The finite set of sources lying inside the Milky Way. -/
def mwSet (w : World) : Finset (Fin w.nSrc) :=
  Finset.univ.filter (fun s => ‖w.pos s‖ ≤ w.galRadius)

/-- Total annihilation gamma-ray luminosity of the Milky Way's sources (W). -/
def totalGamma (w : World) : ℝ := ∑ s ∈ mwSet w, w.gammaLum s

/-- Any lower bound `a` on the accretion rate of every Milky Way source forces the galaxy's
total annihilation gamma-ray luminosity to be at least `2 f a c²`. -/
def Result (w : World) : Prop :=
  ∀ a : ℝ, (∀ s ∈ mwSet w, a ≤ w.accretion s) →
    2 * w.gammaFrac * a * lightSpeed ^ 2 ≤ totalGamma w
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** Result is only the inequality 2·f·a·c² ≤ Σ_MW L_γ, given that every Milky Way source has accretion ≥ a. The English goes further. It says "the galaxy therefore cannot be dark in gamma rays" and that a has "a positive physical lower bound" from Bondi accretion. Neither is in Result: nothing forces a > 0, and the statement holds trivially when a ≤ 0. The Fermi-LAT reading is also not in Result. That reading is weak anyway, because a floor that every source must meet is set by the source that accretes least, so it is close to 0. Result also only needs one source to meet the floor, not all of them. "Galaxy-wide floor" overstates what the formal statement says.
- **FROM_WILD:** NO. The whole physical content sits in the `annihilation` field of the structure: if baryonNumber < 0 then L = 2·f·Ṁ·c², otherwise L = 0. The hypothesis is only used to name one s with baryonNumber s < 0. From there the proof unfolds that definition, uses the fact that every term in the sum is non-negative, and applies the accretion bound. That is instantiating a modelling assumption, which is decorative use. The wild parts play no role: patchy baryogenesis, the η domains, `inherit`, and the "survived the Big Bang" clause all do nothing in the proof. The same result holds for any lump of antimatter that is assumed to annihilate accreted matter. The "why the hypothesis is needed" counterexample only shows that the model sets L = 0 for ordinary stars, which is true by definition.
- **NOVELTY:** Accretion-driven annihilation luminosity as the observable signature of an antistar is the standard method in this literature. Bondi accretion gives L ~ 3×10^35 (M/M☉)² v₆^-3 erg/s, and the earlier 2FGL-based analysis turned it into a bound (N̄*/N* < 4×10⁻⁵ within 150 pc). Dupourqué, Tibaldo and von Ballmoos (2021) do the same with 4FGL-DR2. Papers on X-ray signatures and on antistars and primordial black holes use the same reasoning. The Lean result is a weaker, toy version of this known argument with no length scales.
- **Verdict:** not worth keeping. Nothing in the Lean model makes a positive, so the "gamma-ray floor" has no force. The result rests on an assumption the model builds in, not on the wild claim, and the physics is already established.

Sources:
- [Dupourqué, Tibaldo, von Ballmoos 2021, arXiv:2103.10073](https://www.arxiv.org/pdf/2103.10073)
- [Antimatter in the Universe: Constraints from Gamma-Ray Astronomy, arXiv:1401.7258](https://arxiv.org/pdf/1401.7258)
- [X-ray signature of antistars in the Galaxy, arXiv:2109.12699](https://arxiv.org/pdf/2109.12699)
- [Anti-stars in the Milky Way and primordial black holes, arXiv:2205.14644](https://arxiv.org/pdf/2205.14644)
- [Antimatter in the Milky Way, arXiv:2112.15255](https://arxiv.org/pdf/2112.15255)
- [Where do the AMS-02 anti-helium events come from?, arXiv:1808.08961](https://arxiv.org/pdf/1808.08961)
