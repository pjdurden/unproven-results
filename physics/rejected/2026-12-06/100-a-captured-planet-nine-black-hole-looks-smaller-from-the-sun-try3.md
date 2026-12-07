# A captured Planet Nine black hole looks smaller from the Sun than 40 G M_E / (c² d_Neptune)

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [100-a-captured-planet-nine-black-hole-looks-smaller-from-the-sun-try3.lean](100-a-captured-planet-nine-black-hole-looks-smaller-from-the-sun-try3.lean)

## Result
Take any body that shapes the outer orbits, meaning the distant orbits are apsidally clustered now and would not be clustered without it. Divide that body's radius by its present distance from the Sun. The ratio is less than 40 G M_E / (c² d_N). Here M_E is the Earth's mass and d_N is Neptune's distance from the Sun.

This ratio is the size the body appears to have when seen from the Sun. With real values, 2 G M_E / c² ≈ 8.9 mm, so the bound is about 0.18 m / 4.5×10¹² m ≈ 4×10⁻¹⁴ rad. That is about 10⁻⁸ arcseconds, far below what any telescope can resolve. A planet with the same mass would appear more than ten million times larger. So under the hypothesis the shaping body is effectively a point and cannot be seen directly at any wavelength. Only its gravity or emission from its surroundings could reveal it.

## How it follows from the hypothesis
1. The hypothesis gives a body j₀ that shapes the outer orbits, and says no other body does. So any shaping body j is j₀.
2. Black-hole clause: radius ≤ 2 G m / c². Multiply both sides by c² > 0: radius · c² ≤ 2 G m.
3. Few-Earth-masses clause: m ≤ 20 M_E. Multiply by G > 0 and combine with step 2: radius · c² ≤ 40 G M_E.
4. Capture clause: there is a capture time t_c ≤ now, and for every time in [t_c, now] the body is beyond Neptune. Take the present time: d = ‖x_j(now)‖ > d_N > 0.
5. Multiply step 3 by d_N > 0: radius · c² · d_N ≤ 40 G M_E d_N. Then, because 40 G M_E > 0 and d_N < d, this is less than 40 G M_E d.
6. Both denominators are positive (d > 0 and c² d_N > 0), so clearing them shows that step 5 is the same as radius / d < 40 G M_E / (c² d_N).

## Why the hypothesis is needed
A body that shapes the orbits does not have to be compact. The counterexample reuses the witness Solar System and changes only one thing: the shaping body's radius becomes 100 instead of 6/53. Its dynamics, the clustering and the counterfactual history without the body are all unchanged, so it still shapes the outer orbits. It sits at distance 1, so radius / distance = 100. The bound is 40 · (6/53) / (1/2) ≈ 9.06, and 100 is larger, so Result fails.

Each assumption does a separate job. The black-hole clause limits the radius by the mass. The few-Earth-masses clause limits the mass. The capture clause, with its "stays beyond Neptune" condition, keeps the body far away. Uniqueness carries the conclusion over to every body that shapes the orbits.

```lean
/-- Every body that shapes the outer orbits appears, from the Sun at the present time,
smaller than `40 G M_E / (c^2 d_Neptune)` (radius over heliocentric distance). -/
def Result (w : World) : Prop :=
  ∀ j : Fin w.S.k, Shapes w j →
    w.S.radius j / ‖w.actual.bpos j w.S.now‖ <
      40 * w.S.G * w.S.earthMass / (w.S.c ^ 2 * w.S.neptune)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH, why NO:** The Result paragraph matches the Lean `Result` exactly: for every body that shapes the orbits, radius / ‖x(now)‖ < 40 G M_E / (c² d_N). The numbers are also right: 2GM_E/c² ≈ 8.9 mm, so 20× that is about 0.18 m, and 0.18 / 4.5e12 ≈ 4e-14 rad, about 1e-8 arcsec. The English then goes further than the theorem. It says the body "cannot be seen directly at any wavelength" and that "only its gravity or emission from its surroundings could reveal it". Being too small to resolve does not make something undetectable. Stars are unresolved point sources and we see them easily. The real reason a PBH is dark is that it emits nothing, and neither `Result` nor the hypothesis says anything about emission. The comparison "a planet with the same mass would appear >10⁷ times larger" is also outside the theorem. Since the English claims more than the Lean states, MATCH is NO.
- **FROM_WILD, why NO:** The proof combines three bounds that are written into the definitions: radius ≤ 2Gm/c², which is the definition of `IsBlackHole`; m ≤ 20 M_E, which is the definition of `FewEarthMasses`; and distance > d_N, from the "stays beyond Neptune" part of `Captured`. Put together, they give "Schwarzschild radius of 20 M_E divided by Neptune's distance". That is arithmetic on the assumptions, not physics that follows from them. The orbital dynamics, the clustering and counterfactual history (`Shapes`, `Without`), and `IsPrimordial` are never used, except that the uniqueness clause picks out j. The counterexample only shows that the inequality fails when you drop the radius clause, which is trivially true. Nothing here tests the wild idea of a captured PBH shaping the orbits. The claim also uses only the distance-beyond-Neptune part of `Captured`, not the capture event.
- **NOVELTY, why KNOWN:** The physical content is that Planet Nine as a PBH would be a few cm across, and that comes straight from Scholtz & Unwin and the press coverage ("baseball", "orange", "grapefruit" sized). That it cannot be seen optically or in infrared, and must be found through gravity or gamma rays from its dark-matter halo, is also stated there. Turning that size into an angular size is a one-line calculation. Search: "Planet Nine primordial black hole size grapefruit Schwarzschild radius cannot be seen directly".
- **Verdict:** Not worth keeping. It is the hypothesis's own definitions restated as an inequality, and the English adds a physics claim the theorem does not support.

Sources:
- [arXiv:1909.11090 (Scholtz & Unwin)](https://arxiv.org/abs/1909.11090v1)
- [PRL 125, 051103 (ADS)](https://ui.adsabs.harvard.edu/abs/2020PhRvL.125e1103S)
- [Astronomy: Planet Nine may be a black hole the size of a baseball](https://www.astronomy.com/science/planet-nine-may-be-a-black-hole-the-size-of-a-baseball/)
- [Discover: Planet Nine might be a black hole the size of a baseball](https://www.discovermagazine.com/the-sciences/planet-nine-might-be-a-black-hole-the-size-of-a-baseball)
- [PBS NOVA: Planet Nine probably isn't a black hole](https://www.pbs.org/wgbh/nova/article/planet-nine-primordial-black-hole)
- [HowStuffWorks: Planet Nine black hole](https://science.howstuffworks.com/planet-nine-black-hole.htm)
