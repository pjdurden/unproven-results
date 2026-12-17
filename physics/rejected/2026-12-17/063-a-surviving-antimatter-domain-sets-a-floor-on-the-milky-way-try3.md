# A surviving antimatter domain sets a floor on the Milky Way's annihilation gamma-ray luminosity

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [063-a-surviving-antimatter-domain-sets-a-floor-on-the-milky-way-try3.lean](063-a-surviving-antimatter-domain-sets-a-floor-on-the-milky-way-try3.lean)

## Result

Suppose every source in the Milky Way accretes ordinary interstellar matter at a rate of at least a kg/s. Then the summed annihilation gamma-ray luminosity of the Milky Way's sources is at least 2 f a c² watts, where f is the gamma-ray fraction of the annihilation energy.

Taken the other way round, this is the logic of a Fermi-LAT style test. If the observed annihilation gamma-ray output of the galaxy is below 2 f a c², then no star born in a surviving antimatter domain can sit in the Milky Way. Because c² ≈ 9 × 10¹⁶ m²/s², an accretion floor of 10⁻¹⁰ kg/s already forces more than 10⁷ W of gamma rays with f = 1. Without the hypothesis there is no floor at all: a galaxy of ordinary stars accreting at any rate emits no annihilation gamma rays.

## How it follows from the hypothesis

1. The hypothesis gives a source s inside the Milky Way whose birth domain has a primordial asymmetry η < 0. In other words, an antimatter domain survived from the Big Bang and made a star.
2. Baryon number is conserved (`inherit`), so s has the sign of its birth domain: its net baryon number is negative.
3. Ordinary matter falling onto an antistar annihilates (`annihilation`), so L_γ(s) = 2 f Ṁ(s) c².
4. Ṁ(s) ≥ a and 2 f c² > 0, so L_γ(s) ≥ 2 f a c².
5. Every source has L_γ ≥ 0. For an antistar this holds because f > 0, Ṁ ≥ 0 and c² ≥ 0, and an ordinary star has L_γ = 0. So the sum over Milky Way sources is at least its term for s, which gives the bound.

## Why the hypothesis is needed

Take a galaxy with one ordinary star born in a matter domain, accreting 1 kg/s. Every source accretes at least a = 1 kg/s. Ordinary matter falling on ordinary matter does not annihilate, though, so the total gamma luminosity is 0, which is less than 2c². The floor fails. Only an antistar descended from an antimatter domain turns accreted interstellar gas into gamma rays.

```lean
/-- The finite set of sources lying inside the Milky Way. -/
def mwStars (w : World) : Finset (Fin w.nSrc) :=
  Finset.univ.filter (fun s => ‖w.pos s‖ ≤ w.galRadius)

/-- Gamma-ray floor: if every Milky Way source accretes ordinary matter at rate at least `a`,
the Milky Way's total annihilation gamma-ray luminosity is at least `2 f a c²`. -/
def Result (w : World) : Prop :=
  ∀ a : ℝ, (∀ s, w.inMilkyWay s → a ≤ w.accretion s) →
    2 * w.gammaFrac * a * lightSpeed ^ 2 ≤ ∑ s ∈ mwStars w, w.gammaLum s
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** The English says the same thing as Result: if every Milky Way source accretes at a rate of at least a, then the summed annihilation luminosity over sources in the galaxy is at least 2·f·a·c². The extra prose doesn't change the claim. The "test" paragraph is just the contrapositive under the Hypothesis. The number checks out: 2·1·10⁻¹⁰·9×10¹⁶ ≈ 1.8×10⁷ W, which is more than 10⁷ W. The "no floor without the hypothesis" paragraph is commentary that the plainWorld example backs up. One caveat: the title calls it a floor on the Milky Way's luminosity, but it only adds up the modelled point sources. Diffuse interstellar annihilation isn't included. That's minor.

**From the wild part (NO).**
- Result does need the existential, since plainWorld breaks it. But all the physics sits in the modelling axiom `annihilation`, which sets L_γ = 2fṀc² for any star with negative baryon number. The proof just plugs in the one witness star, applies that axiom, uses Ṁ ≥ a, and notes the other terms are nonnegative. So the result amounts to "an antistar that accretes ordinary matter emits annihilation photons," which the model assumes rather than derives.
- The part that makes the hypothesis wild is that a primordial antimatter domain survived (η < 0). That part does nothing here. `inherit` makes the η < 0 conjunct redundant once baryonNumber < 0 is given, and `eta` never enters the bound.
- The bound is also weak and doesn't grow with the number of antistars. It is one star's accretion luminosity, written as a sum.

**Novelty (KNOWN).** Detecting antistars through gamma rays from interstellar matter annihilating as it accretes onto them is exactly the method of the papers the hypothesis itself cites:
- Dupourqué, Tibaldo & von Ballmoos (2021) searched the 4FGL-DR2 catalogue, found 14 candidates, and combined them with simulations of accretion onto antistars to set limits (about 2.5×10⁻⁶ antistars per normal star near the Sun).
- von Ballmoos (2014) modelled the gamma-ray luminosity from Bondi–Hoyle accretion onto antistars.
- Earlier Bambi & Dolgov work used the same idea.

Verdict: not worth keeping. It is a known mechanism, restated inside a model where it is assumed, and it uses the hypothesis only as a single witness star.

Search: "antistars Milky Way accretion annihilation gamma-ray luminosity Fermi-LAT constraints".

Sources:
- [arXiv:2103.10073 (Dupourqué et al. 2021)](https://arxiv.org/abs/2103.10073)
- [PRD 103, 083016](https://link.aps.org/doi/10.1103/PhysRevD.103.083016)
- [APS Physics synopsis](https://physics.aps.org/articles/pdf/10.1103/Physics.14.s50)
- [arXiv:1401.7258 (von Ballmoos 2014)](https://arxiv.org/pdf/1401.7258)
- [ADS entry](https://ui.adsabs.harvard.edu/abs/2021PhRvD.103h3016D)
