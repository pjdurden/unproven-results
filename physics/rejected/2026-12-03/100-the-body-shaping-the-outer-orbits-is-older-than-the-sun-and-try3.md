# The body shaping the outer orbits is older than the Sun and too small to see from the Sun

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [100-the-body-shaping-the-outer-orbits-is-older-than-the-sun-and-try3.lean](100-the-body-shaping-the-outer-orbits-is-older-than-the-sun-and-try3.lean)

## Result
In any World where the hypothesis holds, some body j shapes the outer orbits and has two properties:

1. It formed before the Sun was born: `formed j < sunBirth`.
2. At the present time its angular radius seen from the Sun is less than 40 G M_E / (c² r_N). Here M_E is the Earth mass and r_N is Neptune's heliocentric distance. The Lean statement writes this without division:
   `radius j · c² · r_N < 40 · G · M_E · |x_j(now)|`.

With real values, G M_E/c² ≈ 4.4 mm and r_N ≈ 4.5 × 10¹² m. That makes the angular radius smaller than about 4 × 10⁻¹⁴ rad. The body fits inside a sphere of radius about 18 cm. Seen from the Sun, it is far too small to block a star in any occultation survey.

## How it follows from the hypothesis
1. Take the body j from the hypothesis. It shapes the outer orbits, is a black hole, is primordial, has a few Earth masses, and was captured.
2. Primordial means `formed j < radEnd`. The Setting includes `radEnd < sunBirth`, so `formed j < sunBirth`.
3. Black hole means `radius ≤ 2 G m / c²`. Since c² > 0, this gives `radius · c² ≤ 2 G m`.
4. A few Earth masses means `m ≤ 20 M_E`. Since G > 0, this gives `2 G m ≤ 40 G M_E`, so `radius · c² ≤ 40 G M_E`.
5. Capture means the body stays beyond Neptune from the capture time t_c up to now. Taking t = now gives `r_N < |x_j(now)|`.
6. Multiply step 4 by r_N > 0. Then multiply step 5 by 40 G M_E > 0. Chaining the two gives `radius · c² · r_N ≤ 40 G M_E r_N < 40 G M_E |x_j(now)|`.

## Why the hypothesis is needed
Shapes and Captured alone fix neither the size nor the age of the body. A captured ice giant or brown dwarf of any radius would satisfy them. The size bound in steps 3 and 4 needs both the black-hole condition and the mass ceiling. The age bound in step 2 needs the body to be primordial. Step 5 needs the body to be captured beyond Neptune. Without those parts of the hypothesis there may be no body at all: the World `eW` has no unseen bodies, so `Result` fails there.

```lean
/-- The body shaping the outer orbits formed before the Sun, and at present its angular
radius seen from the Sun is below `40 G M_E / (c^2 r_Neptune)` (written without division). -/
def Result (w : World) : Prop :=
  ∃ j, Shapes w j ∧ w.S.formed j < w.S.sunBirth ∧
    w.S.radius j * w.S.c ^ 2 * w.S.neptune <
      40 * w.S.G * w.S.earthMass * ‖w.actual.bpos j w.S.now‖
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** Result says radius·c²·r_N < 40·G·M_E·|x_j(now)|. Every factor is positive, so this is the same as radius/|x_j| < 40GM_E/(c² r_N), which is the English angular-radius claim. "Formed before the Sun" is `formed j < sunBirth`, which also matches. The numbers check out: 40 × 4.4 mm ≈ 18 cm, and 0.18 m / 4.5×10¹² m ≈ 4×10⁻¹⁴ rad. The English goes slightly beyond the formal statement in one place. "Far too small to block a star in any occultation survey" is an interpretation that Result does not formalize. It is just commentary on the inequality, so I still answer YES, but that sentence should be cut or marked as commentary.
- **From the wild part.** The proof only chains definitions and modelling assumptions.
  - **Age:** "Primordial" is defined as `formed < radEnd`. The Setting builds in `radEnd < sunBirth`, so "older than the Sun" is just transitivity of `<` on the definition.
  - **Size:** The size bound comes from multiplying the Schwarzschild inequality (radius ≤ 2Gm/c², which is the definition of `IsBlackHole`) by the mass ceiling m ≤ 20 M_E (the definition of `FewEarthMasses`). The result, R ≤ 40GM_E/c², is just the Schwarzschild radius of the heaviest allowed mass.
  - **Distance:** r_N < |x| is read off directly from the `Captured` clause at t = now.

  The hypothesis is used, but only by unpacking definitions and doing arithmetic. No physics is derived: none of the dynamics, the clustering, the Shapes counterfactual or the capture mechanism is used. Saying a few-Earth-mass black hole is centimetre-sized and lies beyond Neptune is a restatement of the hypothesis, not a consequence of it. The "why the hypothesis is needed" argument with `eW` only shows that the hypothesis isn't vacuous. It doesn't make the result non-trivial.
- **Novelty.** This is exactly the size estimate Scholtz & Unwin gave and the popular press repeated: about 4–5 cm Schwarzschild radius for 5 M_E ("baseball" or "grapefruit"). Both the claim that the object is primordial, meaning older than the Sun, and the claim that it is invisible by direct imaging or occultation are the main premises of the original papers and of the 2020 LSST flare-search paper (arXiv:2005.12280). Search used: "Planet Nine primordial black hole size grapefruit Schwarzschild radius 5 Earth masses".
- **Verdict:** Not worth keeping. It is a trivial unpacking of definitions and is already known.

Sources:
- [Space.com – grapefruit-size black hole](https://www.space.com/planet-nine-ancient-black-hole-theory.html)
- [Discover – size of a baseball](https://www.discovermagazine.com/planet-nine-might-be-a-black-hole-the-size-of-a-baseball-40160)
- [Astronomy.com](https://www.astronomy.com/science/planet-nine-may-be-a-black-hole-the-size-of-a-baseball/)
- [PBS NOVA](https://www.pbs.org/wgbh/nova/article/planet-nine-primordial-black-hole)
- [Live Science](https://www.livescience.com/tiny-ancient-black-hole-planet-nine.html)
- [Yahoo News](https://news.yahoo.com/planet-9-actually-black-hole-142200521.html)
- [PRL 125, 051103](https://doi.org/10.1103/physrevlett.125.051103)
- [Space.com forum (LSST paper figures)](https://forums.space.com/threads/is-planet-nine-actually-a-grapefruit-d-black-hole-big-new-telescope-could-find-out.32366)
