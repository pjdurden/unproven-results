# A few-Earth-mass Planet Nine black hole is bound beyond Neptune and denser than 3c⁶/(12800π G³ M_E²)

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [100-a-few-earth-mass-planet-nine-black-hole-is-bound-beyond-nept-try1.lean](100-a-few-earth-mass-planet-nine-black-hole-is-bound-beyond-nept-try1.lean)

## Result
In any World where the hypothesis holds, there is an unseen body with these three properties:

1. At the present time it is farther from the Sun than Neptune.
2. Its present orbital energy relative to the Sun is negative, so it is bound to the Sun.
3. Its mean density (mass divided by the volume of the ball holding that mass) is at least

  ρ_min = 3 c⁶ / (12800 π G³ M_E²),

where M_E is the Earth mass.

For real values of c, G and M_E, ρ_min is about 5·10²⁷ kg/m³. Nuclear matter is about 2·10¹⁷ kg/m³, so the body would be about ten orders of magnitude denser than an atomic nucleus. The bound comes from combining two separate parts of the hypothesis: the black hole condition and the upper mass limit of 20 Earth masses. Either one alone gives no density floor. The black hole condition alone allows any density if the mass is unlimited, and the mass range alone allows any radius.

## How it follows from the hypothesis
1. Take the body j given by the hypothesis. Its clauses give the black hole inequality r ≤ 2Gm/c², the mass range m ≤ 20 M_E, and capture: there is a time t_c ≤ now such that on [t_c, now] the body's energy is negative and its distance from the Sun exceeds Neptune's.
2. Put t = now in the capture clause, which is allowed because t_c ≤ now. This gives properties 1 and 2 of the Result.
3. Since c² > 0, the black hole inequality becomes r c² ≤ 2Gm.
4. Both sides are nonnegative, so cubing keeps the order: (r c²)³ ≤ (2Gm)³ = 8G³m·m².
5. From 0 < m ≤ 20 M_E we get m² ≤ 400 M_E². So (r c²)³ ≤ 3200 G³ M_E² m.
6. Multiply by 4π. This gives 3c⁶·(4/3)πr³ ≤ m·12800π G³ M_E². Since the volume and the constant are positive, clearing the denominators turns this into ρ_min ≤ m / ((4/3)πr³).

## Why the hypothesis is needed
In the allowed World `eW` there are no unseen bodies (k = 0). Nothing in it is bound beyond Neptune, and nothing has any density, so the Result fails there. The general Setting puts no limit on the radius or mass of an unseen body. The density floor only appears when the body shaping the distant orbits is required to be a black hole of at most 20 Earth masses, which is exactly the hypothesis's claim.

```lean
/-- Mean density of unseen body `j`: its mass over the volume of the ball of its radius. -/
def meanDensity (S : Setting) (j : Fin S.k) : ℝ :=
  S.mass j / (4 / 3 * Real.pi * S.radius j ^ 3)

/-- Some unseen body is now bound to the Sun beyond Neptune and has mean density
at least `3 c^6 / (12800 π G^3 M_E^2)`. -/
def Result (w : World) : Prop :=
  ∃ j : Fin w.S.k,
    w.S.neptune < ‖w.actual.bpos j w.S.now‖ ∧
    energy (w.S.G * (w.S.sunMass + w.S.mass j)) (w.actual.bpos j w.S.now)
      (w.actual.bvel j w.S.now) < 0 ∧
    3 * w.S.c ^ 6 / (12800 * Real.pi * w.S.G ^ 3 * w.S.earthMass ^ 2) ≤ meanDensity w.S j
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English text says what Result says and no more: an unseen body that is beyond Neptune now, has negative energy now, and has mean density at least 3c⁶/(12800πG³M_E²). The constant is the mean density of a Schwarzschild ball with m = 20 M_E: 3c⁶/(32πG³m²) with m² = 400 M_E². The numbers check out: r_s(20 M_E) ≈ 17.7 cm, which gives about 5·10²⁷ kg/m³.
- **From the wild part: no.** Properties 1 and 2 come straight from the `Captured` clause by setting t = now, so they are an instantiation. Property 3 is the textbook Schwarzschild bound "a black hole of mass at most M has density at least 3c⁶/(32πG³M²)", with M = 20 M_E plugged in. That uses the definition `r ≤ 2Gm/c²` plus the mass cap the hypothesis writer chose. The physically wild parts play no role: `Shapes` (the body causes the apsidal clustering), uniqueness, `IsPrimordial`, and the actual capture history are unused, apart from reading off the end-time values. Swap "black hole" for "any compact object of at most 20 M_E inside its Schwarzschild radius" and you get the same result. The claimed "combination of two clauses" is simple algebra on definitions. It is not a consequence of Planet Nine being a primordial black hole.
- **Novelty:** The size and density of a few-Earth-mass black hole are standard and appear in all the coverage: about 5 cm for 5 M_E, bowling-ball size for 10 M_E (Scholtz & Unwin 2019, arXiv:1909.11090; Siraj & Loeb 2020, arXiv:2005.12280). The density follows in one line from r_s. Searched "Planet Nine primordial black hole size grapefruit Schwarzschild radius density".
- **Verdict:** Not worth keeping. The result is a known bound applied to the hypothesis's own definitions.

Sources:
- [PBS NOVA: Planet Nine probably isn't a black hole](https://www.pbs.org/wgbh/nova/article/planet-nine-primordial-black-hole)
- [Space.com: Grapefruit-size black hole](https://www.space.com/planet-nine-ancient-black-hole-theory.html)
- [Live Science](https://www.livescience.com/tiny-ancient-black-hole-planet-nine.html)
- [Science Focus](https://www.sciencefocus.com/news/planet-nine-could-be-a-grapefruit-sized-black-hole-say-astrophysicists)
- [Universe Today: flares from comets](https://www.universetoday.com/146917/if-planet-9-is-a-primordial-black-hole-we-might-be-able-to-see-flares-when-it-consumes-comets)
