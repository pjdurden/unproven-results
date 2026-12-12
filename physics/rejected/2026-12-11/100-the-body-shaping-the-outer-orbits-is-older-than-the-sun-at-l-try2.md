# The body shaping the outer orbits is older than the Sun, at least 5e27 kg/m^3 dense on average, and too small to resolve from the Sun

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [100-the-body-shaping-the-outer-orbits-is-older-than-the-sun-at-l-try2.lean](100-the-body-shaping-the-outer-orbits-is-older-than-the-sun-at-l-try2.lean)

## Result
Suppose Planet Nine is a captured primordial black hole of a few Earth masses. Then the body that shapes the outer orbits has three properties:

1. **It is older than the Sun.** It formed before the Sun was born.
2. **It is extremely dense.** Treat its mass as filling a ball of its radius. The mean density is then at least
   ρ* = 3c⁶ / (12800 π G³ M_E²).
   Numerically ρ* ≈ 5 × 10²⁷ kg/m³. That is about ten orders of magnitude above nuclear density, which is about 2 × 10¹⁷ kg/m³.
3. **It looks tiny from the Sun.** At present, its angular radius seen from the Sun is less than
   40 G M_E / (c² · r_Neptune).
   That is about 4 × 10⁻¹⁴ rad, or roughly 10⁻⁸ arcseconds. No telescope can resolve a disc that small, so the body could never be seen directly as an extended object.

## How it follows from the hypothesis
1. Unpack the hypothesis. It gives one body `j` with five properties: `Shapes`, `IsBlackHole` (radius r ≤ 2Gm/c²), `IsPrimordial` (formed before the radiation era ended), `FewEarthMasses` (m ≤ 20 M_E), and `Captured`.
2. **Age.** The body formed before the radiation era ended, and the radiation era ended before the Sun was born (`rad_lt`). So the body is older than the Sun.
3. **Radius bound.** Rewrite the Schwarzschild bound as r c² ≤ 2Gm. Cubing it gives r³c⁶ ≤ 8G³m³.
4. **Density bound.** Write m³ as m · m². Since m² ≤ (20 M_E)², this gives r³c⁶ ≤ 3200 G³ m M_E². Multiply by 4π and cross-multiply the two fractions. The result is 3m/(4πr³) ≥ 3c⁶/(12800 π G³ M_E²). Here both parts of the hypothesis are needed together: the black-hole radius bound pushes the density up, and the upper mass limit stops the bound from weakening for heavier bodies.
5. **Distance.** Evaluate the capture condition at the present time. It says the body is now beyond Neptune, so d > r_Neptune.
6. **Angular radius.** From step 3 and m ≤ 20 M_E, r c² ≤ 40 G M_E. Then r c² r_Neptune < r c² d ≤ 40 G M_E d, which is the claimed bound on r/d.

## Why the hypothesis is needed
Nothing in the model of the Solar System limits the radius, formation time, or density of an unseen body. A Planet Nine made of ordinary rock and ice fits the model just as well, and would have a density near 10³ kg/m³.

In particular, if the world has no unseen bodies at all, nothing shapes the outer orbits, and `Result` fails. The theorem `needs` uses this world. What forces the density above nuclear matter and the angular size down to 10⁻¹⁴ rad is the combination "black hole and at most 20 Earth masses". The age comes from "primordial", and the distance comes from "captured beyond Neptune".

```lean
/-- Mean density of unseen body `j`, with its mass spread over a ball of its radius. -/
def meanDensity (w : World) (j : Fin w.S.k) : ℝ :=
  w.S.mass j / (4 / 3 * Real.pi * w.S.radius j ^ 3)

/-- Present angular radius of unseen body `j` as seen from the Sun (small-angle form). -/
def angularRadius (w : World) (j : Fin w.S.k) : ℝ :=
  w.S.radius j / ‖w.actual.bpos j w.S.now‖

/-- The body shaping the outer orbits predates the Sun, has mean density at least
`3 c^6 / (12800 π G^3 M_E^2)`, and now subtends less than `40 G M_E / (c^2 r_Neptune)`. -/
def Result (w : World) : Prop :=
  ∃ j : Fin w.S.k, Shapes w j ∧ w.S.formed j < w.S.sunBirth ∧
    3 * w.S.c ^ 6 / (12800 * Real.pi * w.S.G ^ 3 * w.S.earthMass ^ 2) ≤ meanDensity w j ∧
    angularRadius w j < 40 * w.S.G * w.S.earthMass / (w.S.c ^ 2 * w.S.neptune)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**MATCH.** The three numbered claims match `Result`. The age claim is `formed < sunBirth`, the density bound is ρ ≥ 3c⁶/(12800πG³M_E²), and the angular-radius bound is r/d < 40GM_E/(c²r_N). I checked the numbers: ρ* ≈ 5.1×10²⁷ kg/m³, and 40GM_E/c² ≈ 0.18 m divided by 4.5×10¹² m gives ≈ 3.9×10⁻¹⁴ rad ≈ 8×10⁻⁹ arcsec. They are correct. But the English claims more than `Result` does. The headline says "too small to resolve from the Sun", and the text says "No telescope can resolve a disc that small… could never be seen directly as an extended object." Those are statements about instruments and observability, which `Result` does not formalise. The text also cites a theorem `needs` that is not in the material given. Neither problem is serious, but under "no more" and "if unsure, NO", MATCH is NO.

**FROM_WILD.** `Result` is just the definitions repackaged:
- **Age:** `IsPrimordial` (formed < radEnd) plus the modelling axiom `rad_lt` (radEnd < sunBirth) give formed < sunBirth in one step. The physics content is "the radiation era ended before the Sun formed", which is a modelling assumption.
- **Density and angular radius:** These are two lines of algebra on `IsBlackHole` (r ≤ 2Gm/c²) and the upper end of `FewEarthMasses` (m ≤ 20M_E), giving r ≤ 40GM_E/c² ≈ 18 cm. This is the Schwarzschild radius of a 20-Earth-mass black hole, i.e. the "size of a ball" already written into the hypothesis's own description. The density bound is that radius bound cubed and inserted into m/(4/3 πr³). The angular bound is the same radius divided by the "beyond Neptune" clause of `Captured`.
- **What is never used:** None of the substantive content (that the body shapes the TNO clustering, that it was captured, that it is primordial in any physical sense) does any work beyond producing the inequalities above. `Shapes` is carried through as decoration. `Result` is a special case, a restatement of "a ≤20 M_E black hole has r ≲ 9 cm × (m/10M_E)", plus arithmetic. It is not a consequence of the wild claim being true.

**NOVELTY.** Scholtz and Unwin (PRL 125, 051103, 2020) already state that a ~5 M_E PBH Planet Nine would be ~5 cm across ("grapefruit/orange-sized"), and that this is why it cannot be imaged. The density and the angular size follow immediately from that. Search: "Planet Nine primordial black hole Schwarzschild radius 5 cm density Scholtz Unwin".

**Verdict:** Not worth keeping. It is a trivial unpacking of the Schwarzschild bound, and the result is already in the source paper and its press coverage.

Sources:
- [What if Planet 9 is a Primordial Black Hole? (arXiv:1909.11090)](https://arxiv.org/abs/1909.11090v1)
- [ar5iv version](https://ar5iv.arxiv.org/html/1909.11090)
- [APS Physics synopsis](https://physics.aps.org/articles/v13/s97)
- [NOVA/PBS: Planet Nine probably isn't a black hole](https://www.pbs.org/wgbh/nova/article/planet-nine-primordial-black-hole)
- [Yahoo/Popular Mechanics: Planet 9 actually a black hole (~5 cm radius)](https://news.yahoo.com/planet-9-actually-black-hole-142200521.html)
- [Durham IPPP: Is Planet 9 a black hole?](https://www.ippp.dur.ac.uk/news/is-planet-9-a-black-hole/)
