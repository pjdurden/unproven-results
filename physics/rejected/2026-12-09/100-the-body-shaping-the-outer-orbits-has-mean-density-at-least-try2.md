# The body shaping the outer orbits has mean density at least 3c^6/(12800 π G^3 M_earth^2)

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [100-the-body-shaping-the-outer-orbits-has-mean-density-at-least-try2.lean](100-the-body-shaping-the-outer-orbits-has-mean-density-at-least-try2.lean)

## Result

In any world where the hypothesis holds, some unseen body shapes the apsidal clustering of the distant orbits. The mean density of that body, mass/((4/3)π radius³), is at least

  3 c^6 / (12800 π G^3 M_earth^2).

With SI values this is about 5 × 10^27 kg/m^3. That is roughly ten billion times nuclear density, and the bound does not depend on the body's actual mass within the allowed range. If Planet Nine is the proposed object, it is denser than an atomic nucleus by a factor of about 10^10.

## How it follows from the hypothesis

1. Unpack the hypothesis to get a body j with `Shapes w j`, `IsBlackHole w j` (r ≤ 2Gm/c²) and `FewEarthMasses w j` (m ≤ 20 M_E).
2. Multiply the black hole condition by c² > 0: r c² ≤ 2Gm (`le_div_iff₀`).
3. Cube both sides. Both are nonnegative, so r³ c⁶ ≤ 8 G³ m³ (`pow_le_pow_left₀`).
4. From 0 < m ≤ 20 M_E we get m² ≤ 400 M_E², so 8G³m³ = 8G³m·m² ≤ 3200 G³ m M_E².
5. Cross-multiply the target inequality (`div_le_div_iff₀`). It becomes 4π r³c⁶ ≤ 12800 π G³ M_E² m, which is π times step 3 combined with step 4.
6. Steps 1 to 5 give the density bound for j, and step 1 supplies `Shapes w j`.

The black hole clause makes the radius tiny. The upper mass cap keeps the density bound from collapsing, because the Schwarzschild density falls like 1/m², so the heaviest allowed hole has the lowest density. Without either clause, no density bound follows.

## Why the hypothesis is needed

The world `nW` keeps the dynamics of the satisfiability witness `wW` and changes only the body's radius to 10. The same body still shapes the distant orbits (`nShapes`: they are clustered, and deleting the body removes the clustering). But it is no longer compact. Its mean density is (6/53)/((4000/3)π), which is below the bound 3/(12800 π (6/53)²). So `Result` fails in a world that has a genuine shaping perturber. What fails is the black hole content of the hypothesis.

```lean
/-- Mean density of unseen body `j`. -/
def meanDensity (w : World) (j : Fin w.S.k) : ℝ :=
  w.S.mass j / ((4/3) * Real.pi * w.S.radius j ^ 3)

/-- Some body shapes the outer orbits, and its mean density is at least
`3 c^6 / (12800 π G^3 M_earth^2)`. -/
def Result (w : World) : Prop :=
  ∃ j, Shapes w j ∧
    3 * w.S.c ^ 6 / (12800 * Real.pi * w.S.G ^ 3 * w.S.earthMass ^ 2) ≤ meanDensity w j
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Reject. This is the textbook mean density of a Schwarzschild black hole with the mass cap plugged in. It adds nothing to the Planet Nine idea.

- **MATCH.** The headline claim says what `Result` says: some body that shapes the orbits has mass/((4/3)πr³) ≥ 3c⁶/(12800πG³M_E²). The SI figure is about 5×10²⁷ kg/m³; my own check gives 5.1×10²⁷. Nuclear density is about 2.3×10¹⁷ kg/m³, so "about 10¹⁰ times nuclear density" is right. Neither number is part of the formal statement, but they are fair glosses. The English text points to `nW`/`nShapes`, which are not in the code I was given, so I could not see that counterexample.
- **FROM_WILD.** The proof uses only two clauses, and both are definitions: `IsBlackHole` (r ≤ 2Gm/c²) and the upper half of `FewEarthMasses` (m ≤ 20 M_E). The density of any body inside its Schwarzschild radius is at least 3c⁶/(32πG³m²). Put in m = 20 M_E and you get 3c⁶/(32π·400·G³M_E²) = 3c⁶/(12800πG³M_E²), which is the bound exactly. The proof never uses the parts that make the hypothesis wild:
  - the body is primordial,
  - it was captured,
  - it is the unique body shaping the orbits,
  - the dynamics, or the TNO clustering.

  `Shapes w j` is simply carried over from the hypothesis to the conclusion. The result is a special case of "black holes are denser than ρ_S(m)", fed an upper bound from the modelling choice of 20 M_E. It is decorative use of the hypothesis on known physics. It also tells us nothing new: Scholtz and Unwin already state the radius as about 5 cm, the size of a grapefruit or baseball. Once you have that radius, "denser than nuclear matter by many orders of magnitude" is immediate. No observable, no new constraint and no test comes out of it.
- **NOVELTY.** The density of a Schwarzschild black hole, ρ = 3c⁶/(32πG³M²), is standard. Every popular write-up of the Planet Nine black-hole proposal gives the few-centimetre radius, which fixes the density. My search ("Schwarzschild mean density … Planet Nine primordial black hole size") found the proposal and its size estimates:
  - [Scholtz & Unwin, PRL 125, 051103](https://ui.adsabs.harvard.edu/abs/2020PhRvL.125e1103S)
  - [Astronomy.com](https://www.astronomy.com/science/planet-nine-may-be-a-black-hole-the-size-of-a-baseball/)
  - [Space.com](https://www.space.com/planet-nine-ancient-black-hole-theory.html)
  - [Discover](https://www.discovermagazine.com/planet-nine-might-be-a-black-hole-the-size-of-a-baseball-40160)
  - [NOVA/PBS](https://www.pbs.org/wgbh/nova/article/planet-nine-primordial-black-hole)
  - [Live Science](https://www.livescience.com/tiny-ancient-black-hole-planet-nine.html)

  The density bound is a one-line consequence of those figures and is not presented as new anywhere.

Sources:
- [What if Planet 9 is a Primordial Black Hole? (ADS)](https://ui.adsabs.harvard.edu/abs/2020PhRvL.125e1103S)
- [Astronomy.com – Planet Nine may be a black hole the size of a baseball](https://www.astronomy.com/science/planet-nine-may-be-a-black-hole-the-size-of-a-baseball/)
- [Space.com – grapefruit-size black hole](https://www.space.com/planet-nine-ancient-black-hole-theory.html)
- [Discover Magazine](https://www.discovermagazine.com/planet-nine-might-be-a-black-hole-the-size-of-a-baseball-40160)
- [NOVA/PBS](https://www.pbs.org/wgbh/nova/article/planet-nine-primordial-black-hole)
- [Live Science](https://www.livescience.com/tiny-ancient-black-hole-planet-nine.html)
