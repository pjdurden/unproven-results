# The shaping body is under 40 G M_E / c^2 in radius and denser than 3c^6/(12800 π G^3 M_E^2)

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [100-the-shaping-body-is-under-40-g-m-e-c-2-in-radius-and-denser-try1.lean](100-the-shaping-body-is-under-40-g-m-e-c-2-in-radius-and-denser-try1.lean)

## Result
If the Hypothesis holds, some body shapes the outer orbits, and that body has two properties:

1. Its radius is at most 40 G M_E / c^2, about 18 cm for real constants.
2. Its mean density m / ((4/3) π r^3) is at least 3 c^6 / (12800 π G^3 M_E^2), about 5 × 10^27 kg/m^3. That is roughly ten orders of magnitude above nuclear density.

So the object that shapes trans-Neptunian orbits would be a ball you could hold in your hands, packing several Earth masses at a density no ordinary or neutron-star matter reaches.

## How it follows from the hypothesis
1. The Hypothesis gives a body j that shapes the orbits, with r ≤ 2Gm/c^2 (black hole) and m ≤ 20 M_E (few Earth masses).
2. Radius: write the black-hole bound as r c^2 ≤ 2Gm. Since G m ≤ G (20 M_E), we get r c^2 ≤ 40 G M_E, so r ≤ 40 G M_E / c^2.
3. Density, cubing step: from 0 < r ≤ 2Gm/c^2 we get r^3 ≤ (2Gm/c^2)^3. Since (2Gm/c^2)·c^2 = 2Gm, this gives r^3 c^6 ≤ 8 G^3 m^3.
4. Density, mass step: m^2 ≤ (20 M_E)^2, so m^3 = m·m^2 ≤ m (20 M_E)^2. Combined with step 3, r^3 c^6 ≤ 8 G^3 m (20 M_E)^2.
5. Clearing both positive denominators turns the density inequality into 3c^6 · (4/3) π r^3 ≤ m · 12800 π G^3 M_E^2. The left side equals 4π (r^3 c^6), and the right side equals 4π · 8 G^3 m (20 M_E)^2. Step 4 closes it.

## Why the hypothesis is needed
In a Solar System with no unseen bodies (k = 0), nothing shapes the outer orbits, so no body has these properties and Result fails. The bounds also depend on the black-hole and mass conditions of the claim. Without them, a body of ordinary density, or one more massive than 20 M_E, would break the inequalities.

```lean
/-- Mean density of the body, treated as a uniform ball of its radius. -/
def meanDensity (w : World) (j : Fin w.S.k) : ℝ :=
  w.S.mass j / (4 / 3 * Real.pi * w.S.radius j ^ 3)

/-- The density floor `3 c^6 / (12800 π G^3 M_E^2)`. -/
def densityFloor (S : Setting) : ℝ :=
  3 * S.c ^ 6 / (12800 * Real.pi * S.G ^ 3 * S.earthMass ^ 2)

/-- Some body shapes the outer orbits, is at most `40 G M_E / c^2` in radius,
and is denser than the floor. -/
def Result (w : World) : Prop :=
  ∃ j, Shapes w j ∧
    w.S.radius j ≤ 40 * w.S.G * w.S.earthMass / w.S.c ^ 2 ∧
    densityFloor w.S ≤ meanDensity w j
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The body of the English section matches Result: "at most 40 G M_E / c^2" and "at least 3c^6/(12800 π G^3 M_E^2)". The headline does not. It says "under" and "denser than", which are strict inequalities, while Lean uses ≤. It also says "the shaping body", which implies one unique body, while Result says only "∃ j, Shapes w j". Uniqueness is in the Hypothesis but was dropped from Result. Some claims in the prose are not in Result at all: "no ordinary or neutron-star matter reaches" this density, and the object is "a ball you could hold". I checked the numbers and they hold up: 40GM_E/c² ≈ 0.177 m, the density floor ≈ 5.1×10^27 kg/m³, and nuclear density is ≈ 2.3×10^17, so the gap is about 10 orders of magnitude. Because the headline overstates what Result says, I answer NO under the "if unsure, NO" rule.
- **FROM_WILD.** Result uses only two parts of the Hypothesis: `IsBlackHole` (r ≤ 2Gm/c²) and the upper half of `FewEarthMasses` (m ≤ 20 M_E). Everything else follows by algebra. Radius: r ≤ 2G(20M_E)/c². Density: cube the radius bound, then use m² ≤ (20M_E)². This just says that a black hole of at most 20 M_E has a Schwarzschild radius of at most 40GM_E/c², and that its mean density is at least 3/(4π r_s²·…) evaluated at that radius. That is an instance of the definition of the Schwarzschild radius, not a consequence of the hypothesis. `IsPrimordial`, `Captured` and uniqueness are never used. The dynamical part, `Shapes`, the part that actually needed the elaborate N-body model, only supplies the existence of some j. The "Why the hypothesis is needed" section (it fails when k = 0) shows only that some body has to exist. It does not show the wild physics carries any weight. Result is a weakened restatement of "a ≤20 M_E black hole", so it is decorative.
- **Witness note (supports the verdict).** The Lean witness for `sat` is a toy model. It has unit constants, mass = radius = 6/53, and a "known" field `wKn` built specifically so that the TNO sits in equilibrium. The Hypothesis is satisfiable only in this degenerate sense, so nothing physical has been tested.
- **NOVELTY.** This is textbook material. The size of a black hole as a function of its mass in Earth masses, roughly 9 mm per M_E, is stated in Scholtz & Unwin (arXiv:1909.11090) and repeated widely in the press: about 5 cm for 5 M_E, "bowling-ball/grapefruit size" for 10 M_E. The density bound is the standard ρ ∝ c⁶/(G³M²) scaling of black-hole density. Search: "Planet Nine primordial black hole size bowling ball 5 cm Schwarzschild radius Earth masses". Sources: [Gizmodo](https://gizmodo.com/what-if-planet-nine-is-a-bowling-ball-size-black-hole-1838527880), [Live Science](https://www.livescience.com/tiny-ancient-black-hole-planet-nine.html), [Space.com](https://www.space.com/planet-nine-ancient-black-hole-theory.html), [Discover](https://www.discovermagazine.com/the-sciences/planet-nine-might-be-a-black-hole-the-size-of-a-baseball), [NOVA/PBS](https://www.pbs.org/wgbh/nova/article/planet-nine-primordial-black-hole), [NBC News](https://nbcnews.com/mach/science/our-solar-system-s-mysterious-planet-9-may-actually-be-ncna1061516), [arXiv:1909.11090](https://arxiv.org/abs/1909.11090).
- **Verdict:** not worth keeping.
