# The body shaping the outer orbits is at most 18 cm across and about 10^10 times denser than an atomic nucleus

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [100-the-body-shaping-the-outer-orbits-is-at-most-18-cm-across-an-try3.lean](100-the-body-shaping-the-outer-orbits-is-at-most-18-cm-across-an-try3.lean)

## Result

Suppose the hypothesis holds. Then every body that shapes the outer orbits has two properties:

1. **Small radius.** Its radius R satisfies R ≤ 40 G M_E / c^2. With real values this is about 18 cm.
2. **Huge mean density.** Its mean density ρ = m / ((4/3) π R^3) satisfies ρ ≥ 3 c^6 / (12800 π G^3 M_E^2). With real values this is about 5 × 10^27 kg/m^3, roughly 10^10 times nuclear density.

So whatever produces the clustering of the distant orbits would be no larger than a grapefruit and far denser than any star, white dwarf or neutron star.

## How it follows from the hypothesis

1. **Only one shaping body.** Unpack the hypothesis. It gives a body j0 that shapes the orbits, and the uniqueness clause says any shaping body j equals j0. The black-hole and mass conditions therefore apply to every shaping body.
2. **Remove the division.** The black-hole condition says R ≤ 2Gm/c^2. Multiplying out gives R c^2 ≤ 2Gm.
3. **Radius bound.** The mass condition gives m ≤ 20 M_E. Together with step 2 this gives R c^2 ≤ 40 G M_E, so R ≤ 40 G M_E / c^2.
4. **Cube the inequality.** Cubing step 2 gives (R c^2)^3 ≤ (2Gm)^3 = 8 G^3 m^2 · m.
5. **Bound one factor of m^2.** Squaring the mass condition gives m^2 ≤ (20 M_E)^2. So c^6 R^3 ≤ 3200 G^3 M_E^2 m.
6. **Density bound.** Cross-multiply the density inequality, using that both denominators are positive. It reduces to 4π c^6 R^3 ≤ 12800 π G^3 M_E^2 m, which is step 5 multiplied by 4π.

The density bound gets stronger as the mass gets smaller, so it is the upper end of the mass range, not the lower end, that sets the guaranteed minimum density.

## Why the hypothesis is needed

The model treats the unseen bodies as point masses. Nothing in the dynamics, the clustering, or the "without this body" comparison depends on the body's radius. So the dynamics alone allow a body that shapes the orbits to be arbitrarily large and dilute. Only the black-hole claim, combined with the few-Earth-mass window, ties the radius to G, c and M_E.

The counterexample `bW` shows this. It is the satisfying world from the frozen statement with the radius changed to 1000. Its single body still clusters the orbits, and deleting it still unclusters them. But its radius is far above 40 G M_E / c^2 (which is 240/53 in those units), so Result fails.

```lean
/-- Mean density of unseen body `j`, treating it as a uniform ball of its radius. -/
def meanDensity (w : World) (j : Fin w.S.k) : ℝ :=
  w.S.mass j / (4 / 3 * Real.pi * w.S.radius j ^ 3)

/-- Every body that shapes the outer orbits is smaller than `40 G M_E / c^2` and has mean
density at least `3 c^6 / (12800 π G^3 M_E^2)`. -/
def Result (w : World) : Prop :=
  ∀ j, Shapes w j →
    w.S.radius j ≤ 40 * w.S.G * w.S.earthMass / w.S.c ^ 2 ∧
    3 * w.S.c ^ 6 / (12800 * Real.pi * w.S.G ^ 3 * w.S.earthMass ^ 2) ≤ meanDensity w j
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails.** Result bounds the radius: R ≤ 40GM_E/c². That works out to about 17.7 cm (2GM_E/c² ≈ 8.87 mm, times 20). But the English headline says "at most 18 cm across", which is a diameter. The correct diameter bound is about 35 cm, so the English claims twice as much as Result proves. The headline also says "about 10^10 times denser". Result only gives a lower bound: ρ ≥ 3c⁶/(12800πG³M_E²) ≈ 5×10²⁷ kg/m³, about 2×10¹⁰ times nuclear density. "About" turns a bound into an estimate. The extra sentences ("no larger than a grapefruit", "far denser than any star") go further than the formal statement.
- **FROM_WILD fails.** Result uses only two clauses of the hypothesis: IsBlackHole (R ≤ 2Gm/c²) and the upper half of FewEarthMasses (m ≤ 20M_E). From those it is arithmetic: put the mass bound into the Schwarzschild inequality, then cube it for the density. It is just the statement that "a black hole of at most 20 Earth masses lies within the Schwarzschild radius of 20 Earth masses". Nothing in Result touches the dynamics, the clustering or "Shapes" (apart from picking out the body), or the capture or primordial-origin parts, which are what make the proposal wild. The counterexample `bW` only shows that dropping the definitional size clause breaks a size conclusion. That is a restatement of the definitions, not physics.
- **NOVELTY: KNOWN.** The size of a black hole with Planet Nine's mass is the standard headline from Scholtz & Unwin (2019/2020) and the press coverage of it: radius about 4–5 cm at 5 M_E, "grapefruit"- or "baseball"-sized. The density follows from that at once. Sources: [Space.com](https://www.space.com/planet-nine-ancient-black-hole-theory.html), [Live Science](https://www.livescience.com/tiny-ancient-black-hole-planet-nine.html), [Astronomy.com](https://www.astronomy.com/science/planet-nine-may-be-a-black-hole-the-size-of-a-baseball/), [Discover](https://www.discovermagazine.com/the-sciences/planet-nine-might-be-a-black-hole-the-size-of-a-baseball), [NOVA/PBS](https://www.pbs.org/wgbh/nova/article/planet-nine-primordial-black-hole), [Yahoo News](https://news.yahoo.com/planet-9-actually-black-hole-142200521.html), [PRL 125, 051103](https://doi.org/10.1103/physrevlett.125.051103), [space.com forum on the LSST paper](https://forums.space.com/threads/is-planet-nine-actually-a-grapefruit-d-black-hole-big-new-telescope-could-find-out.32366).
- **Verdict:** not worth keeping. It is a mis-stated (radius vs. diameter) restatement of the Schwarzschild-radius definition for the top of the mass range.
