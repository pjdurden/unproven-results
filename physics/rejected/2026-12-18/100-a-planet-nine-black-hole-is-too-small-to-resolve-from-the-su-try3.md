# A Planet Nine black hole is too small to resolve from the Sun and denser than any star

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [100-a-planet-nine-black-hole-is-too-small-to-resolve-from-the-su-try3.lean](100-a-planet-nine-black-hole-is-too-small-to-resolve-from-the-su-try3.lean)

## Result

Suppose a body shapes the apsidal clustering of the distant orbits, is a black hole of a few Earth masses (at most 20 M_E) and was captured. Then two bounds hold. Here r is its radius, m its mass, d its present heliocentric distance, r_N the distance of Neptune and M_E the Earth mass:

1. **Angular size seen from the Sun:**
   c² r_N r < 40 G M_E d, that is, r / d < 40 G M_E / (c² r_N).
   For the real Solar System this is below about 4·10⁻¹⁴ rad, roughly 10⁻⁸ arcsec. No telescope could resolve the body directly.
2. **Density:**
   c⁶ r³ ≤ 3200 G³ M_E² m, that is, m / r³ ≥ c⁶ / (3200 G³ M_E²).
   This gives a mean density of about 5·10²⁷ kg/m³, roughly ten orders of magnitude above nuclear density.

Both bounds use only the Earth mass, Neptune's distance and the constants G and c. Neither depends on the unknown mass or orbit of the body.

## How it follows from the hypothesis

1. Take the body j from the hypothesis. It shapes the outer orbits and satisfies the black-hole, few-Earth-mass and capture conditions.
2. Capture gives a time t_c ≤ now such that on the interval [t_c, now] the body stays beyond Neptune. Evaluating at the present time gives r_N < d.
3. The black-hole condition r ≤ 2Gm/c² becomes r c² ≤ 2Gm after multiplying by c² > 0.
4. The upper mass bound m ≤ 20 M_E gives 2Gm ≤ 40 G M_E, so r c² ≤ 40 G M_E.
5. **Angular bound:** multiply step 4 by r_N > 0. Then use r_N < d and 40 G M_E > 0 to get c² r_N r ≤ 40 G M_E r_N < 40 G M_E d.
6. **Density bound:**
   - Both sides of step 3 are nonnegative. Cube it: r³c⁶ ≤ 8G³m³.
   - From m ≤ 20 M_E, square to get m² ≤ 400 M_E².
   - Multiply by 8G³m ≥ 0: 8G³m³ ≤ 3200 G³ M_E² m.
   - Chaining these gives c⁶ r³ ≤ 3200 G³ M_E² m.

## Why the hypothesis is needed

- **Black-hole condition:** this is the only thing that ties the radius to the mass. An ordinary rocky or icy planet of a few Earth masses beyond Neptune has a radius of thousands of kilometres. It violates both bounds by many orders of magnitude.
- **Upper mass bound:** without it, the bounds could not be stated in terms of the Earth mass.
- **Capture:** this places the body beyond Neptune at present. Without it, the distance d could be arbitrarily small.
- **A world where the Result fails:** in a world with no unseen bodies, nothing shapes the outer orbits, so the Result fails there.

```lean
/-- Some body shapes the outer orbits. Seen from the Sun now, its angular radius is below
`40 G M_E / (c^2 r_Neptune)`, and its mass-to-radius-cubed ratio is at least
`c^6 / (3200 G^3 M_E^2)`. -/
def Result (w : World) : Prop :=
  ∃ j, Shapes w j ∧
    w.S.c ^ 2 * w.S.neptune * w.S.radius j <
      40 * w.S.G * w.S.earthMass * ‖w.actual.bpos j w.S.now‖ ∧
    w.S.c ^ 6 * w.S.radius j ^ 3 ≤
      3200 * w.S.G ^ 3 * w.S.earthMass ^ 2 * w.S.mass j
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**MATCH.** The formal Result is close to the English, but the English claims more than the Result proves.
- **Overstated claims.** "Too small to resolve" and "no telescope could resolve the body directly" come from plugging in real values. Lean proves only the inequality c² r_N r < 40 G M_E d. "Denser than any star" is also commentary, not part of Result.
- **Misread radius.** `radius` is defined as the "radius of the region holding the mass", but the English treats it as a physical size that can be resolved. For a black hole, the size an observer would see is set by the photon sphere and shadow, not by this radius.
- **"Angular radius" is loose.** r/d is the small-angle form of it, which is acceptable.
- **Unstated assumption.** "Neither depends on the unknown mass or orbit" holds only because m ≤ 20 M_E is assumed.
- **The numbers check out.** G M_E/c² ≈ 4.4 mm, so 40 G M_E/c² ≈ 0.18 m. Dividing by r_N ≈ 4.5×10¹² m gives about 4×10⁻¹⁴ rad. c⁶/(3200 G³ M_E²) ≈ 2×10²⁸ kg/m³, which gives a mean density of about 5×10²⁷ kg/m³.

Because the English goes past the formal statement, and I was told to answer NO when unsure, I answer NO.

**FROM_WILD.** Result follows in a few lines of algebra from three conjuncts:
- `IsBlackHole`, i.e. r ≤ 2Gm/c²;
- the upper half of `FewEarthMasses`, i.e. m ≤ 20 M_E;
- `Captured`, used only to get ‖bpos(now)‖ > r_N.

The "wild" content does no work. `IsPrimordial` is unused, and so is uniqueness of the shaper. `Shapes` is copied straight through. Nothing about the dynamics, the clustering or the microhalo matters. The density bound just restates the Schwarzschild condition, cubed, with the mass cap plugged in. Any object of at most 20 M_E that sits inside its Schwarzschild radius satisfies both bounds, wherever it came from. Read physically, the result says a black hole is smaller than its Schwarzschild radius and lies beyond Neptune. This is a decorative use of the hypothesis.

**NOVELTY.** The size estimate is standard and appears in the source paper itself. Scholtz & Unwin, and the press coverage of their paper, say a black hole of about 5 M_E has a horizon of about 5 cm (an orange), and about 10 M_E would be bowling-ball size. Saying it cannot be resolved by imaging is why the paper proposes indirect searches, through microhalo annihilation, accretion flares and lensing, instead of direct imaging. Expressing the bounds in terms of G, c, M_E and r_N is only a change of notation.

**Verdict:** not worth keeping. It is a back-of-envelope Schwarzschild-radius estimate dressed up as a theorem.

Searches: "Planet Nine primordial black hole Schwarzschild radius 5 cm size of a bowling ball Scholtz Unwin".

Sources:
- [What if Planet 9 is a Primordial Black Hole? (arXiv 1909.11090)](https://arxiv.org/abs/1909.11090v1)
- [ar5iv HTML version](https://ar5iv.arxiv.org/html/1909.11090)
- [APS Physics synopsis](https://physics.aps.org/articles/v13/s97)
- [PBS NOVA: Planet Nine probably isn't a black hole](https://www.pbs.org/wgbh/nova/article/planet-nine-primordial-black-hole)
- [NBC News coverage](https://nbcnews.com/mach/science/our-solar-system-s-mysterious-planet-9-may-actually-be-ncna1061516)
- [Durham IPPP news](https://www.ippp.dur.ac.uk/news/is-planet-9-a-black-hole/)
