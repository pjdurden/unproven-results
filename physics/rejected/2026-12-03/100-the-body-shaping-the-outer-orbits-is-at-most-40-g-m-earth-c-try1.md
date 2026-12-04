# The body shaping the outer orbits is at most 40 G M_Earth / c^2 across and once had exactly zero orbital energy

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [100-the-body-shaping-the-outer-orbits-is-at-most-40-g-m-earth-c-try1.lean](100-the-body-shaping-the-outer-orbits-is-at-most-40-g-m-earth-c-try1.lean)

## Result
In any world where the hypothesis holds, some unseen body has all three of these properties:
1. It shapes the outer orbits: the distant orbits are clustered now, and deleting this body would leave them unclustered.
2. Its matter fits inside a radius of 40 G M_Earth / c^2. For real constants that is under 18 cm, so this object, whose pull organizes orbits hundreds of AU away, is smaller than a football.
3. At some instant between the Sun's birth and the present, its heliocentric two-body orbital energy, v^2/2 - G(M_sun + m)/r, was exactly zero. At that moment its path was exactly parabolic, the boundary between escaping and being bound.

## How it follows from the hypothesis
1. The hypothesis supplies a body j. Body j shapes the outer orbits, lies inside its Schwarzschild radius (radius ≤ 2Gm/c^2), has mass m ≤ 20 M_Earth, and was captured. Capture means two things: there is a time s ≥ sunBirth when its energy was positive, and a later time tc ≤ now from which its energy is negative.
2. Size bound (`radius_bound`): since m ≤ 20 M_Earth and G > 0, we get 2Gm ≤ 2G·20 M_Earth. Dividing by c^2 > 0 gives radius ≤ 40 G M_Earth / c^2.
3. The energy varies continuously in time (`energy_contAt`). On [sunBirth, now], Newton's law for the bodies gives derivatives of both position and velocity, so both are continuous. The body never sits on an occupied place, and the Sun's place (the origin) is always occupied. So its distance from the Sun is never zero, and the function v^2/2 - μ/r is continuous at every time in that interval.
4. Crossing through zero (`zero_cross`): on [s, tc] the energy runs from a positive value to a negative one. By the intermediate value theorem it equals zero at some t in [s, tc], which lies inside [sunBirth, now].
5. Putting steps 1 to 4 together proves `main`.

## Why the hypothesis is needed
The setting allows Solar Systems with no unseen bodies at all, such as the world `eW` with k = 0. In that world no body shapes anything, nothing is compact, and nothing ever passes through zero energy, so Result fails (`needs`). The zero-energy instant relies on the capture claim combined with the continuity that comes from Newtonian motion. The size bound relies on the claims that the body is a black hole and has a few Earth masses.

```lean
def Result (w : World) : Prop :=
  ∃ j, Shapes w j ∧ w.S.radius j ≤ 40 * w.S.G * w.S.earthMass / w.S.c ^ 2 ∧
    ∃ t ∈ Set.Icc w.S.sunBirth w.S.now,
      energy (w.S.G * (w.S.sunMass + w.S.mass j)) (w.actual.bpos j t) (w.actual.bvel j t) = 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails because of the English wording.** The numbered Result in the English does match the Lean `Result`: shapes the outer orbits, radius ≤ 40·G·M_Earth/c², and energy exactly 0 at some t in [sunBirth, now]. But the headline says "at most 40 G M_Earth/c² across". "Across" means diameter, while Lean bounds the radius. The gloss "under 18 cm … smaller than a football" makes it worse. 40·G·M_E/c² ≈ 40 × 4.43 mm ≈ 17.7 cm. That is a radius, so the allowed diameter goes up to about 35 cm. A football is about 22 cm across, so the bound does not make the object smaller than a football. The English claims more than Lean proves.
- **The size bound is arithmetic.** It is radius ≤ 2Gm/c² (the `IsBlackHole` definition) combined with m ≤ 20·M_E (the `FewEarthMasses` definition), multiplied out. The only thing taken from the hypothesis is a numeric bound that was written into it. The "primordial" part and the physics of black-hole formation are never used.
- **The zero-energy instant follows from the definitions.** `Captured` is defined as energy > 0 at time s and energy < 0 at a later time tc. Energy is continuous because the modelling assumptions in `BodiesObey` give the motion derivatives and keep the body away from the Sun. The intermediate value theorem then gives energy = 0. Any captured body of any nature passes through a parabolic instant. This holds for a captured free-floating planet too, and it has nothing to do with being a primordial black hole. The physics is also empty: the osculating two-body energy crossing zero is how the encoding defines capture, not a finding.
- **Overall:** both conjuncts restate or specialize the hypothesis's own definitions plus the modelling assumptions. The "wild" content is decorative. The `needs` witness (k = 0) only shows that a world with no unseen bodies fails. It does not show the result depends on the black-hole claim.
- **Novelty:** Scholtz & Unwin (PRL 125, 051103, 2020) already state that a ~5 M_E black hole is a few centimetres across, the "grapefruit/bowling ball" figure in press coverage. My search did not find the centimetre number itself, but it follows directly from r_s = 2Gm/c². Their capture analysis treats Planet Nine as going from unbound to bound. Both pieces of the Result are standard.
- **Verdict:** discard.

Sources: [arXiv:1909.11090](https://arxiv.org/abs/1909.11090v1) ; [ar5iv full text](https://ar5iv.arxiv.org/html/1909.11090) ; [PRL DOI](https://doi.org/10.1103/physrevlett.125.051103) ; [APS Physics summary](https://physics.aps.org/articles/v13/s97) ; [ADS record](https://ui.adsabs.harvard.edu/abs/2020PhRvL.125e1103S)
