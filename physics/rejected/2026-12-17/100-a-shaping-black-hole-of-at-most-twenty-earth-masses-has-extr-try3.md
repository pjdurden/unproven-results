# A shaping black hole of at most twenty Earth masses has extreme surface gravity and density

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [100-a-shaping-black-hole-of-at-most-twenty-earth-masses-has-extr-try3.lean](100-a-shaping-black-hole-of-at-most-twenty-earth-masses-has-extr-try3.lean)

## Result

In every World where the hypothesis holds, some body `j` shapes the distant orbits (they are clustered, and would not be without `j`). That body satisfies two bounds, where `G` is the gravitational constant, `c` is the speed of light, `M_E` is the Earth's mass, and `m` and `r` are the body's mass and radius:

1. Its surface gravity `G m / r^2` is at least `c^4 / (80 G M_E)`.
2. Its mass per cubed radius `m / r^3` is at least `c^6 / (3200 G^3 M_E^2)`. Its mean density is `3/(4π)` times this, so the mean density is at least `3 c^6 / (12800 π G^3 M_E^2)`.

Neither bound depends on `m` or `r`; each depends only on the constants and on the Earth's mass. In SI units the first bound is about `2.5 × 10^17 m/s^2`. The second gives a mean density of about `5 × 10^27 kg/m^3`, roughly `10^10` times nuclear density.

Both bounds come from the upper end of the mass range. A black hole that holds its mass inside the Schwarzschild radius gets denser, and has stronger surface gravity, as its mass goes down. So it is the ceiling of twenty Earth masses, not the floor, that sets these lower limits.

## How it follows from the hypothesis

1. Unpack `Hypothesis w` to get a body `j` with `Shapes w j`, `IsBlackHole w j` (`r ≤ 2 G m / c^2`) and `FewEarthMasses w j`. Keep its upper bound `m ≤ 20 M_E`. The Setting gives `G, c, m, r, M_E > 0`.
2. Clear the denominator in the black-hole condition: `r c^2 ≤ 2 G m`.
3. Both sides of step 2 are nonnegative, so it can be squared and cubed: `(r c^2)^2 ≤ (2 G m)^2` and `(r c^2)^3 ≤ (2 G m)^3`.
4. Surface gravity. From step 3, `c^4 r^2 ≤ 4 G^2 m^2`. The term `4 G^2 m (20 M_E - m)` is nonnegative, so `4 G^2 m^2 ≤ 80 G^2 m M_E`. Together, `c^4 r^2 ≤ G m (80 G M_E)`. Dividing by the positive quantities `r^2` and `80 G M_E` gives `c^4/(80 G M_E) ≤ G m / r^2`.
5. Density. From step 3, `c^6 r^3 ≤ 8 G^3 m^3`. Squaring the mass bound gives `m^2 ≤ (20 M_E)^2`, so `G^3 m ((20 M_E)^2 - m^2) ≥ 0`. Adding eight times this to the previous inequality gives `c^6 r^3 ≤ 3200 G^3 m M_E^2`. Dividing by `r^3` and `3200 G^3 M_E^2` gives the second bound.
6. The body `j` from step 1, together with `Shapes w j` and the bounds from steps 4 and 5, witnesses `Result w`.

## Why the hypothesis is needed

The result only uses `Shapes`, `IsBlackHole` and the upper end of `FewEarthMasses`.

- **The black-hole condition does the work.** A body made of ordinary matter with the same mass and orbital effect could have any radius, and then neither bound holds. For example, a rocky planet of ten Earth masses has surface gravity of tens of m/s^2.
- **The mass ceiling sets the floor.** Without the upper limit on mass, a heavier black hole would make both bounds as small as you like.
- **A shaping body must exist.** The `needs` theorem uses the frozen empty world `eW`. It has no unseen bodies at all, so no body shapes the distant orbits and `Result` fails there.

```lean
/-- Newtonian surface gravity at the edge of the region holding the mass of body `j`. -/
def SurfaceGravity (w : World) (j : Fin w.S.k) : ℝ :=
  w.S.G * w.S.mass j / w.S.radius j ^ 2

/-- Mass over cubed radius of body `j`; its mean density is `3 / (4 π)` times this. -/
def MassPerCubedRadius (w : World) (j : Fin w.S.k) : ℝ :=
  w.S.mass j / w.S.radius j ^ 3

/-- Some body shapes the distant orbits, and its surface gravity is at least `c^4/(80 G M_E)`
and its mass per cubed radius at least `c^6/(3200 G^3 M_E^2)`. -/
def Result (w : World) : Prop :=
  ∃ j : Fin w.S.k, Shapes w j ∧
    w.S.c ^ 4 / (80 * w.S.G * w.S.earthMass) ≤ SurfaceGravity w j ∧
    w.S.c ^ 6 / (3200 * w.S.G ^ 3 * w.S.earthMass ^ 2) ≤ MassPerCubedRadius w j
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says the same thing as `Result`. There is some extra commentary, but it is consistent with the Lean. Checking the SI figures: c⁴/(80 G M_E) ≈ 8.1e33 / (80 × 3.99e14) ≈ 2.5e17 m/s². The density bound is c⁶/(3200 G³ M_E²) ≈ 2.1e28, and times 3/(4π) that gives ≈ 5e27 kg/m³. That is about 2×10¹⁰ times nuclear density (≈2.3e17), so "roughly 10^10" is fair. Two small problems. The text cites a "`needs` theorem" but the code calls it `notAlways`. And the 3/(4π) density factor appears only in a docstring, not in `Result`. Neither one is a real mismatch.
- **Does it rest on the wild claim? No.** The proof uses `IsBlackHole` (r ≤ 2Gm/c²) and the ceiling m ≤ 20 M_E. Combining them is one line of algebra: r ≤ 40 G M_E/c², and so Gm/r² ≥ c⁴/(80 G M_E). `Shapes w j` is only carried along to fill the existential and plays no role in the bounds. Nothing about Planet Nine is used: not the clustering, not the capture, not the primordial origin, not the dynamics. The result is just "a black hole of at most 20 Earth masses has radius at most about 18 cm." It is the Schwarzschild relation restated for a given mass range, so it follows from definitions in the model and textbook GR, not from the wild hypothesis. The step from Newtonian "surface gravity" to a horizon is also physically empty, since a black hole has no material surface and Gm/r² at r ≤ r_s is not a meaningful observable. That makes the headline numbers decoration rather than a prediction.
- **Novelty.** Scholtz & Unwin and the press coverage already state the size: about 5 cm radius for 5 M⊕ (orange or grapefruit), and bowling-ball size for 10 M⊕. Extreme surface gravity and density follow at once from that and are standard. This is not worth keeping.

Sources:
- [arXiv 1909.11090](https://arxiv.org/abs/1909.11090v1)
- [ar5iv version](https://ar5iv.arxiv.org/html/1909.11090)
- [APS Physics](https://physics.aps.org/articles/v13/s97)
- [PBS NOVA](https://www.pbs.org/wgbh/nova/article/planet-nine-primordial-black-hole)
- [IPPP Durham](https://www.ippp.dur.ac.uk/news/is-planet-9-a-black-hole/)
