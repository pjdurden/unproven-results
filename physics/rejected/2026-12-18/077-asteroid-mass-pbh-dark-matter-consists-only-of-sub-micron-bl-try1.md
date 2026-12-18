# Asteroid-mass PBH dark matter consists only of sub-micron black holes that outlive the universe by a factor of 10^7

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [077-asteroid-mass-pbh-dark-matter-consists-only-of-sub-micron-bl-try1.lean](077-asteroid-mass-pbh-dark-matter-consists-only-of-sub-micron-bl-try1.lean)

## Result
Suppose all dark matter is primordial black holes with masses between 1e17 and 1e23 g. Then all of the dark-matter density is held in black holes that satisfy both of these conditions:
- each one's Hawking lifetime is above 1e25 s, which is more than 2×10^7 times the present age of the universe;
- each one's Schwarzschild radius is below 1e-4 cm (one micron).

In symbols: the PBH mass density in the set {M : lifetime M > 1e25 s and r_s(M) < 1e-4 cm} equals ρ_DM.

This makes the dark matter extremely stable. Evaporation over the next ten million cosmic ages could not remove a measurable fraction of it. Each black hole would also be smaller than a bacterium while weighing as much as an asteroid.

## How it follows from the hypothesis
1. **Lifetime bound (`lifetime_big`).** For M ≥ 1e17 g, M³ ≥ 1e51 and π ≥ 3. Substituting these into 5120 π G² M³ / (ħ c⁴) gives a lifetime above 1e25 s. The CGS constants are checked exactly with rational arithmetic.
2. **Radius bound (`radius_small`).** For M ≤ 1e23 g, r_s = 2GM/c² ≤ about 1.5e-5 cm, which is below 1e-4 cm.
3. **Inclusion.** Steps 1 and 2 show that the mass window [1e17, 1e23] lies inside the set of black holes that are both long-lived and sub-micron.
4. **Lower bound.** A measure can only grow on a larger set, so the PBH density in that set is at least the density in the window. The hypothesis says the window density is ρ_DM.
5. **Upper bound.** The density in the set is at most the total PBH density. The World axiom `pbh_le_DM` caps that total at ρ_DM.
6. **Conclusion.** Steps 4 and 5 together give equality.

## Why the hypothesis is needed
In a world with no PBHs (`emptyWorld`), the long-lived, sub-micron set holds zero density, not ρ_DM = 1, so the Result fails there. The World axioms only remove black holes that have already evaporated. They do not force any dark matter into black holes that are long-lived or small. Only the hypothesis puts all of ρ_DM into such black holes.

```lean
/-- The dark matter is entirely in black holes that live longer than 1e25 s and
are smaller than one micron. -/
def Result (w : World) : Prop :=
  w.pbh {M : ℝ | (10 : ℝ) ^ 25 < lifetime M ∧ schwarzschildRadius M < 1 / 10 ^ 4}
    = ENNReal.ofReal w.ρDM
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The core statement matches Result: the PBH density in {lifetime > 1e25 s and r_s < 1e-4 cm} equals ρ_DM. The numbers also check out. Lifetime at 1e17 g ≈ 8e25 s. 1e25 / 4.35e17 ≈ 2.3e7, so "2×10^7" is right. r_s at 1e23 g ≈ 1.5e-5 cm. But the English adds physical claims Result does not state. "Evaporation over the next ten million cosmic ages could not remove a measurable fraction" is not formalized. Neither is "extremely stable" or "smaller than a bacterium." The title's "consists only of" also needs extra steps: finiteness, plus pbh_le_DM, to put zero mass on the complement. Since the English claims more than the Lean says, the answer is NO.
- **FROM_WILD.** The proof has three parts, none of which uses the physics of the hypothesis:
  - It evaluates two closed-form formulas at the endpoints of the window: M³ for the lifetime and linear M for r_s.
  - It uses measure monotonicity on a superset.
  - It uses the modelling axiom pbh_le_DM for the upper bound.
  The hypothesis is used only as "all mass is in [1e17, 1e23]". Any interval inside roughly [5e16 g, 6.7e23 g] gives the same result. Nothing depends on PBHs actually being the dark matter. It is a restated unit conversion: "the window's masses have these lifetimes and radii." Also, the pbh_survive axiom is never used. The hypothesis is decorative here.
- **NOVELTY.** This is textbook. PBHs above about 5e14–1e15 g outlive the universe. Asteroid-mass PBHs have sub-atomic horizons, about 1.5e-10 m at 1e20 g, which is far below 1 µm. The ~1e7 × t_U lifetime at 1e17 g follows directly from the standard τ ∝ M³ formula. Note also that the "1 micron" bound is loose by about 10 orders of magnitude for most of the window. That makes it look impressive while saying little.
- **Verdict:** not worth keeping. It is a trivial consequence of measure monotonicity plus well-known numbers, and the English claims more than the Lean does.
- **Searches:** "asteroid-mass primordial black holes 1e17-1e23 g Schwarzschild radius lifetime much longer than age of universe". Sources:
  - [arXiv:2406.03114 (Tinyakov review, asteroid-mass window)](https://arxiv.org/abs/2406.03114)
  - [UNLV primordial black hole notes](https://www.physics.unlv.edu/~jeffery/astro/black_hole/black_hole_primordial.html)
  - [arXiv:2503.19227 (τ ≈ 1.98e-34 M³ yr)](https://arxiv.org/pdf/2503.19227)
  - [arXiv:2612.16062 (PhD thesis, R_s ≈ 1.5e-10 m at 1e20 g)](https://arxiv.org/pdf/2612.16062)
  - [arXiv:2507.02396 (PBHs above ~1e15 g lose only a sub-percent fraction of their mass)](https://arxiv.org/pdf/2507.02396)
