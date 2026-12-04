# The Sun's tide on the orbit-shaping body today is less than 6400 G³ M_⊙ M_E² / (c⁶ d_N³) times its own surface gravity

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [100-the-sun-s-tide-on-the-orbit-shaping-body-today-is-less-than-try2.lean](100-the-sun-s-tide-on-the-orbit-shaping-body-today-is-less-than-try2.lean)

## Result

Take any World in which the hypothesis holds. Then some unseen body j shapes the outer orbits (it is the one the hypothesis names). At the present time it satisfies a tidal bound:

  2 G M_⊙ R / d³  <  (6400 G³ M_⊙ M_E² / (c⁶ d_N³)) · (G m / R²)

Here:
- R is the body's radius and m is its mass.
- d is its present heliocentric distance.
- d_N is Neptune's distance.

The left side is the Sun's tidal acceleration across the body. The last factor is the body's surface gravity. So the Sun's tide is a fixed tiny fraction of the body's self-gravity. That fraction depends only on G, c, M_⊙, M_E and d_N, and not on the unknown mass, size or orbit.

With real values:
- G M_⊙/c² ≈ 1477 m
- G M_E/c² ≈ 4.4 mm
- d_N ≈ 4.5×10¹² m

This gives a fraction of about 2×10⁻³⁶. A conventional icy or rocky planet of 10 M_E and 2.5 Earth radii at the same distance has a ratio of about 3×10⁻¹². That is roughly 24 orders of magnitude larger. If the hypothesis holds, Planet Nine is rigid against the Sun's tide to one part in 10³⁵.

## How it follows from the hypothesis

1. The hypothesis gives a body j with these properties:
   - `Shapes w j`
   - it is a black hole: R ≤ 2Gm/c²
   - it has a few Earth masses, so m ≤ 20 M_E
   - it was captured, so there is a time tc ≤ now after which it stays beyond Neptune.
2. Capture applied at t = now (now lies in [tc, now]) gives d_N < d.
3. Multiplying the black-hole bound by c² gives R c² ≤ 2Gm. Cubing it gives (R c²)³ ≤ (2Gm)³ (lemma `cube_le`).
4. From the mass cap, m² ≤ (20 M_E)².
5. From step 2, d_N³ < d³ (lemma `cube_lt`).
6. Clearing denominators turns the claim into 2GMR · c⁶ d_N³ R² < 6400 G³ M M_E² · Gm · d³. A chain of inequalities proves this:
   - The left side equals 2GM d_N³ (R c²)³.
   - By step 3 this is at most 16 G⁴ M d_N³ m · m².
   - By step 4 this is at most 6400 G⁴ M M_E² m d_N³.
   - By step 5 this is less than 6400 G⁴ M M_E² m d³ (lemma `tide_key`).

## Why the hypothesis is needed

The tidal ratio equals 2 M_⊙ R³/(m d³). It is tiny only because the black-hole condition caps R³ at 8G³m³/c⁶. The few-Earth-mass condition turns the leftover m² into a constant. Capture puts d beyond Neptune at the present time. An ordinary planet breaks the bound by about 24 orders of magnitude.

Formally, `needs` uses the world with no unseen bodies. There, no body shapes the orbits, so `Result` fails.

```lean
/-- Tidal acceleration of the Sun across a body of radius `R` at heliocentric distance `d`. -/
def solarTide (S : Setting) (R d : ℝ) : ℝ := 2 * S.G * S.sunMass * R / d ^ 3

/-- Surface gravity of a body of mass `m` and radius `R`. -/
def surfaceGravity (S : Setting) (m R : ℝ) : ℝ := S.G * m / R ^ 2

/-- The body shaping the outer orbits feels, at present, a solar tide smaller than
`6400 G^3 M_sun M_E^2 / (c^6 d_N^3)` times its own surface gravity. -/
def Result (w : World) : Prop :=
  ∃ j : Fin w.S.k, Shapes w j ∧
    solarTide w.S (w.S.radius j) ‖w.actual.bpos j w.S.now‖ <
      (6400 * w.S.G ^ 3 * w.S.sunMass * w.S.earthMass ^ 2 / (w.S.c ^ 6 * w.S.neptune ^ 3)) *
        surfaceGravity w.S (w.S.mass j) (w.S.radius j)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** `Result` says that some body j shapes the outer orbits (`Shapes w j`) and that `2GM_⊙R/d³ < (6400 G³M_⊙M_E²/(c⁶d_N³))·(Gm/R²)` at `now`. The English says the same thing. The numbers it adds (about 2×10⁻³⁶ for the fraction, about 3×10⁻¹² for an icy planet) are commentary, not claims in the Lean.
  - Caveat: once R is at or below the Schwarzschild radius, the Newtonian `surfaceGravity` Gm/R² has no physical meaning. Calling it the body's "self-gravity" or "rigidity" is the English's reading, not something the Lean shows.
  - On wording alone, though, the English matches the Lean.
- **From the wild part: no.** The result is a few lines of algebra on three bounds:
  - the black-hole bound R ≤ 2Gm/c²;
  - the mass cap m ≤ 20 M_E;
  - d > d_N, taken from `Captured` at t = now.
  
  The tide over self-gravity ratio is 2M_⊙R³/(m d³). Put the Schwarzschild bound in for R³ and you get 16G³M_⊙m²/(c⁶d³), which is under the constant. That is the textbook fact that a black hole (R ~ GM/c²) feels almost no tide far from a disrupter. Nothing comes from the core claim:
  - `Shapes` is carried along only to pick out j.
  - `IsPrimordial` is never used.
  - The orbit dynamics (`Without`, clustering) play no part.
  
  The "wild" part is used only by plugging the definition of `IsBlackHole` into a Newtonian formula, which is trivial. Any object below its Schwarzschild radius, with any origin and any role in the orbits, satisfies the same bound.
  
  The claim that an ordinary planet breaks the bound by 24 orders of magnitude just restates that planets are not compact. The `needs` example (a world with no unseen bodies) fails only because no j exists, not because of anything physical.
- **Physics value.** Even if true, the result predicts nothing you could observe. A tide this small on a black hole changes no measurement. Tidal effects on Planet Nine are not how anyone would test the hypothesis; the proposed tests are LSST accretion flares from disrupted Oort-cloud bodies and annihilation signals from a dark-matter microhalo. Not worth keeping.
- **Search.** One query: "Planet Nine primordial black hole tidal disruption Roche limit Schwarzschild radius compact object". I found no paper stating this exact inequality. The underlying idea, that a black hole of size about GM/c² cannot be tidally disrupted and only disrupts other bodies, is standard. For example, Siraj and Loeb note that the Schwarzschild scale only matters relative to the disruption radius of infalling bodies. Sources:
  - [Siraj & Loeb, arXiv:2005.12280](https://arxiv.org/pdf/2005.12280)
  - [Scholtz & Unwin, arXiv:1909.11090](https://arxiv.org/abs/1909.11090v1)
  - [PRL 125, 051103](https://ui.adsabs.harvard.edu/abs/2020PhRvL.125e1103S)
  - [Tidal Love numbers in PBH searches, arXiv:2408.14207](https://arxiv.org/pdf/2408.14207)
  - [PBS NOVA article](https://www.pbs.org/wgbh/nova/article/planet-nine-primordial-black-hole)
