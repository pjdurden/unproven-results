# The body shaping the outer orbits is older than the Sun and has mean density at least c^6/(3200 G^3 M_E^2)

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [100-the-body-shaping-the-outer-orbits-is-older-than-the-sun-and-try1.lean](100-the-body-shaping-the-outer-orbits-is-older-than-the-sun-and-try1.lean)

## Result
Take any Solar System in which the hypothesis holds. Then some unseen body, call it j, satisfies three things:

1. Its mean density, mass(j)/radius(j)^3, is at least c^6 / (3200 G^3 M_E^2), where M_E is the Earth's mass. Up to the factor 4π/3 this is a density. For M_E ≈ 6×10^24 kg the bound is about 10^32 kg/m^3, which is far above nuclear density.
2. It formed before the Sun was born.
3. It is bound to the Sun today and lies beyond Neptune today.

## How it follows from the hypothesis
1. The hypothesis gives a body j that is a black hole (radius ≤ 2Gm/c^2), primordial (formed before the end of the radiation era), at most 20 Earth masses, and captured.
2. Multiplying the black-hole bound by c^2 gives r c^2 ≤ 2Gm. Both sides are nonnegative, so cubing keeps the inequality: c^6 r^3 ≤ 8 G^3 m^3.
3. From 0 < m ≤ 20 M_E we get m^2 ≤ 400 M_E^2. Then 8 G^3 m^3 = 8 G^3 m · m^2 ≤ 3200 G^3 M_E^2 · m.
4. Clearing the positive denominators turns this into c^6/(3200 G^3 M_E^2) ≤ m/r^3 (lemma `dens`). This density bound only needs the black-hole condition and the upper mass bound. The lower mass bound is not used.
5. The Setting has radEnd < sunBirth. So "formed before the end of the radiation era" gives formed < sunBirth.
6. Captured gives a time tc ≤ now such that the body is bound, with energy computed using G(M_sun + m), and beyond Neptune at every time in [tc, now]. Taking t = now gives item 3.

## Why the hypothesis is needed
The Result says an unseen body with these properties exists. In the empty world `eW` there are no unseen bodies (k = 0), so the Result fails there. The density bound in particular comes only from the black-hole condition together with the few-Earth-mass cap. An ordinary planet of the same mass would miss the bound by more than 30 orders of magnitude.

```lean
/-- Some unseen body has mean density at least `c^6/(3200 G^3 M_E^2)`, formed before
the Sun, and is now bound to the Sun beyond Neptune. -/
def Result (w : World) : Prop :=
  ∃ j : Fin w.S.k,
    w.S.c ^ 6 / (3200 * w.S.G ^ 3 * w.S.earthMass ^ 2) ≤ w.S.mass j / w.S.radius j ^ 3 ∧
    w.S.formed j < w.S.sunBirth ∧
    energy (w.S.G * (w.S.sunMass + w.S.mass j)) (w.actual.bpos j w.S.now)
      (w.actual.bvel j w.S.now) < 0 ∧
    w.S.neptune < ‖w.actual.bpos j w.S.now‖
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails in two places.**
  - The English title says "the body shaping the outer orbits." `Result` only says "∃ j", some unseen body. It does not mention `Shapes`, and the shaping body is never identified. The title therefore claims more than the theorem proves. The body of the English correctly says "some unseen body."
  - The number in the English is wrong. With c ≈ 3×10⁸, G ≈ 6.67×10⁻¹¹ and M_E ≈ 6×10²⁴, the bound c⁶/(3200 G³ M_E²) ≈ 7.3×10⁵⁰ / 3.4×10²² ≈ 2×10²⁸ kg/m³. The English says about 10³², so it is off by roughly four orders of magnitude. The claim that it is "far above nuclear density" (about 2×10¹⁷) is still true.
- **FROM_WILD fails because every part of `Result` follows directly from a definition or a modelling assumption.**
  - The density bound comes from `IsBlackHole` (r ≤ 2Gm/c²) plus the 20 M_E cap. Cube the first, then use m² ≤ 400 M_E². This is just algebra on the definition of the Schwarzschild radius.
  - "Formed before the Sun" is `IsPrimordial` combined with the built-in Setting field `rad_lt : radEnd < sunBirth`. That field is a modelling assumption.
  - "Bound and beyond Neptune now" is `Captured` evaluated at t = now.
  - None of the parts that make the hypothesis wild are used: that the body shapes the clustering, that it is the only such body, or the capture history before tc. The hypothesis acts as a bundle of definitions that gets unpacked, so the "result" is a weakened restatement of what was assumed.
  - The "why the hypothesis is needed" argument (the empty world with k = 0) only shows that `Result` asserts existence. It does not show that the conclusion depends on any physics.
- **NOVELTY: KNOWN.** The mean density of a black hole, ρ = 3c⁶/(32πG³M²), is textbook. It scales as M⁻² and gives about 10²⁸ kg/m³ for a few-Earth-mass black hole. That Planet Nine as a primordial black hole would be dense and older than the Sun is part of the original proposal (Scholtz & Unwin, PRL 125, 051103). Searched: "Schwarzschild black hole mean density 3c^6/(32 pi G^3 M^2) Planet Nine primordial black hole density".
- **Verdict:** not worth keeping. It is a trivial consequence of the definitions, the English overclaims, and the numeric example is wrong.

Sources:
- [What if Planet 9 is a Primordial Black Hole? (ADS)](https://ui.adsabs.harvard.edu/abs/2020PhRvL.125e1103S)
- [doi.org/10.1103/physrevlett.125.051103](https://doi.org/10.1103/physrevlett.125.051103)
- [PBS NOVA: Planet Nine probably isn't a black hole](https://www.pbs.org/wgbh/nova/article/planet-nine-primordial-black-hole)
- [Primordial Black Holes review (arXiv:1503.01166)](https://arxiv.org/pdf/1503.01166)
- [Living in a Low Density Black Hole (arXiv:1312.0340)](https://arxiv.org/pdf/1312.0340)
