# The orbit-shaping body is denser than 3c⁶/(12800 π G³ M⊕²), about 5×10²⁷ kg/m³

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [100-the-orbit-shaping-body-is-denser-than-3c-12800-g-m-about-5-1-try1.lean](100-the-orbit-shaping-body-is-denser-than-3c-12800-g-m-about-5-1-try1.lean)

## Result
In every World where the hypothesis holds, at least one unseen body shapes the outer orbits. Every body that does so has a mean density of at least

ρ ≥ 3 c⁶ / (12800 π G³ M⊕²),

where the mean density is mass divided by (4/3)π·radius³. With SI values this floor is about 5×10²⁷ kg/m³. That is roughly ten billion times nuclear density. No planet, white dwarf or neutron star can be this dense, so this rules out every non-collapsed explanation for the body.

## How it follows from the hypothesis
1. The hypothesis supplies a body `j` that shapes the outer orbits. It also says every shaping body equals `j`. So the shaping set is non-empty, and any shaping `i` can be rewritten to `j`.
2. The black-hole condition r ≤ 2Gm/c² becomes r·c² ≤ 2Gm after multiplying through by c² > 0.
3. Both sides are non-negative, so cubing keeps the inequality: c⁶r³ ≤ 8G³m³ = 8G³m·m².
4. The few-Earth-masses bound gives 0 < m ≤ 20 M⊕, so m² ≤ 400 M⊕². This gives c⁶r³ ≤ 3200 G³M⊕²·m.
5. Cross-multiplying the two positive denominators turns the density claim into 4π·c⁶r³ ≤ 4π·3200 G³M⊕² m, which is step 4 multiplied by 4π.

## Why the hypothesis is needed
The empty Solar System `eW` has no unseen bodies, so no body shapes the outer orbits and the existence part of the Result fails. Any World satisfying the hypothesis has such a body, and the density floor needs the black-hole bound on its radius together with the upper bound of 20 Earth masses.

```lean
/-- Lower bound on the mean density forced by being a black hole of at most twenty Earth masses. -/
def densityFloor (S : Setting) : ℝ :=
  3 * S.c ^ 6 / (12800 * Real.pi * S.G ^ 3 * S.earthMass ^ 2)

/-- Mean density of an unseen body: mass over the volume of the ball holding it. -/
def meanDensity (S : Setting) (j : Fin S.k) : ℝ :=
  S.mass j / (4 / 3 * Real.pi * S.radius j ^ 3)

/-- Some body shapes the outer orbits, and every such body is denser than the floor. -/
def Result (w : World) : Prop :=
  (∃ j, Shapes w j) ∧ ∀ j, Shapes w j → densityFloor w.S ≤ meanDensity w.S j
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The headline does match `Result`. It says some body shapes the outer orbits and every such body has mass/((4/3)πr³) ≥ 3c⁶/(12800πG³M⊕²). The number checks out: with SI values I get ≈5.1×10²⁷ kg/m³. That is about 2×10¹⁰ times nuclear density, so "ten billion times" is fair. The problem is the next sentence: "No planet, white dwarf or neutron star can be this dense, so this rules out every non-collapsed explanation." `Result` says nothing like that, and the claim is circular. The floor only applies after the hypothesis has already assumed the body is a black hole (`IsBlackHole`), so it cannot rule out any rival explanation. A hostile referee would reject that overclaim.
- **From the wild part.** No. The bound is the standard density of an object inside its own Schwarzschild radius, ρ ≥ 3c⁶/(32πG³m²), with m ≤ 20 M⊕ plugged in (32·400 = 12800). It uses only two clauses as plain inequalities: `IsBlackHole` (r ≤ 2Gm/c²) and the upper half of `FewEarthMasses`. The physically interesting parts (shaping the orbits, primordial origin, capture) play no role. `Shapes` matters only because it supplies "some body exists" and lets the uniqueness clause relabel shaping bodies as j. The result is textbook GR algebra applied to a mass range the authors chose themselves, so it is a special case of known physics.
- **Novelty.** Known. The Schwarzschild size of a few-Earth-mass black hole is ≈4.4 cm radius at 5 M⊕, popularly the "grapefruit/baseball" size. That figure is in Scholtz & Unwin and in the press coverage, and its density follows immediately. I searched "Planet Nine primordial black hole 5 Earth masses Schwarzschild radius 9 cm grapefruit density". None of the hits quotes this exact 20 M⊕ density floor, but it is a one-line consequence of known results and not a new finding.
- **Verdict.** Not worth keeping. The result is trivial algebra on the modelling definitions, and the English oversells it.

Sources:
- [Scholtz & Unwin, arXiv:1909.11090](https://arxiv.org/abs/1909.11090v1)
- [PRL 125, 051103 (ADS)](https://ui.adsabs.harvard.edu/abs/2020PhRvL.125e1103S)
- [Space.com: grapefruit-size black hole](https://www.space.com/planet-nine-ancient-black-hole-theory.html)
- [Astronomy.com: baseball-size](https://www.astronomy.com/science/planet-nine-may-be-a-black-hole-the-size-of-a-baseball/)
- [PBS NOVA](https://www.pbs.org/wgbh/nova/article/planet-nine-primordial-black-hole)
