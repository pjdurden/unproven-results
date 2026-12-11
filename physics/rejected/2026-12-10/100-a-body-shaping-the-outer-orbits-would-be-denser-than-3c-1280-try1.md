# A body shaping the outer orbits would be denser than 3c⁶/(12800π G³ M⊕²), and some distant orbit is eccentric

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [100-a-body-shaping-the-outer-orbits-would-be-denser-than-3c-1280-try1.lean](100-a-body-shaping-the-outer-orbits-would-be-denser-than-3c-1280-try1.lean)

## Result

If the hypothesis holds, two things follow:

1. **At least one distant small body is on a non-circular orbit today.** Its osculating eccentricity vector is nonzero.
2. **Any body that shapes the outer orbits has a high mean density.** Its mass divided by the volume of the ball holding that mass is at least

   ρ_min = 3c⁶ / (12800 π G³ M⊕²).

With SI values this is about 5×10²⁷ kg/m³. That is roughly ten billion times nuclear density. The bound needs no astrophysics beyond the two inequalities in the hypothesis: the body lies inside its own Schwarzschild radius, and it has at most twenty Earth masses.

## How it follows from the hypothesis

1. Unpack `Hypothesis w`. This gives a body `j` that shapes the outer orbits, the fact that any shaping body equals `j`, and the facts that `j` is a black hole and has between half and twenty Earth masses.
2. From `Shapes w j`, the orbits are clustered now: κ ≤ resultant, with κ > 0.
3. Suppose every distant body had a zero eccentricity vector. Then each apsis direction `‖0‖⁻¹ • 0` is zero. The sum of the directions is zero, so the resultant is zero, which contradicts κ > 0. So some eccentricity vector is nonzero.
4. Take any shaping body `i`. Uniqueness gives `i = j`, so the black-hole and mass bounds apply to `i`.
5. The black-hole condition r ≤ 2Gm/c² becomes r c² ≤ 2Gm. Cubing it gives c⁶ r³ ≤ 8 G³ m³.
6. The mass bound m ≤ 20 M⊕ gives m² ≤ 400 M⊕².
7. Cross-multiply the density inequality. It becomes 4π c⁶ r³ ≤ 12800 π G³ M⊕² m. Step 5 gives 4π c⁶ r³ ≤ 32π G³ m³, and step 6 gives 32π G³ m · m² ≤ 32π G³ m · 400 M⊕². Together these prove the inequality.

## Why the hypothesis is needed

In a world with no unseen bodies and no distant small bodies, the first part asks for a distant body with an eccentric orbit, and there is none. So the Result fails there. The density floor also uses the hypothesis in an essential way. A body that is not a black hole, or that is heavier than twenty Earth masses, can have any density at all.

```lean
/-- Lower bound on the mean density forced by a black hole of at most twenty Earth masses. -/
def densityFloor (S : Setting) : ℝ :=
  3 * S.c ^ 6 / (12800 * Real.pi * S.G ^ 3 * S.earthMass ^ 2)

/-- Mean density of body `j`: mass over the volume of the ball holding it. -/
def meanDensity (S : Setting) (j : Fin S.k) : ℝ :=
  S.mass j / ((4 / 3) * Real.pi * S.radius j ^ 3)

def Result (w : World) : Prop :=
  (∃ i, eccVec (w.S.G * w.S.sunMass) (w.actual.tpos i w.S.now) (w.actual.tvel i w.S.now) ≠ 0) ∧
  ∀ j, Shapes w j → densityFloor w.S ≤ meanDensity w.S j
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The English claim says what Result says: some current eccentricity vector is nonzero, and every body that shapes the orbits has mean density at least 3c⁶/(12800πG³M⊕²). The SI figure checks out at about 5×10²⁷ kg/m³. That is about 2×10¹⁰ times nuclear density (~2.3×10¹⁷ kg/m³), so "roughly ten billion" is a loose but harmless round-down.

**FROM_WILD.** Neither part depends on the wild content.
- **Part 1** (some orbit is eccentric) uses only the modelling definition of "Shapes", i.e. clustering with κ > 0. An all-zero set of apsis vectors has resultant 0 < κ. This has nothing to do with primordial black holes, capture, or Planet Nine. It is a property of how "clustered" was defined.
- **Part 2** (density floor) is a two-line algebra exercise. It combines r ≤ 2Gm/c² with m ≤ 20M⊕ in the textbook black-hole mean density ρ = 3c⁶/(32πG³M²), then sets M = 20M⊕: 32·400 = 12800. "Primordial", "captured", the lower mass bound and the clustering dynamics are never used.
- The uniqueness clause only moves the bounds from j to any shaping body i. That is bookkeeping, not physics.
- So the hypothesis is used in an instantiated, decorative way. It is just the definitions IsBlackHole and FewEarthMasses plugged into a standard formula. The "Why the hypothesis is needed" section only shows that Result isn't a tautology, not that it rests on the wild idea.

**NOVELTY.** The mean density of a black hole of mass M, ρ = 3c⁶/(32πG³M²), is standard material. It also follows from a Newtonian escape-velocity argument. Scholtz and Unwin already give the corresponding size: a 5 M⊕ black hole has a Schwarzschild radius of about 9 cm, roughly the "ball" in the hypothesis. A density bound at 20 M⊕ adds nothing.

Verdict: not worth keeping. It is a correct but trivial consequence of the definitions, plus a modelling artifact.

Sources:
- [arXiv 1909.06006 ,  Five misconceptions about black holes](https://arxiv.org/pdf/1909.06006)
- [arXiv 1701.04592 ,  Regular black holes from semi-classical down to Planckian size](https://arxiv.org/pdf/1701.04592)
- [arXiv 1506.01957 ,  Black Holes and the Scientific Process](https://arxiv.org/pdf/1506.01957)
- [PhysicsForums ,  Do all black holes have the same density?](https://www.physicsforums.com/threads/do-all-black-holes-have-the-same-density.870027/)
- [arXiv 1909.11090 (Scholtz & Unwin)](https://arxiv.org/abs/1909.11090)
