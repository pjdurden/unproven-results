# Asteroid-mass PBH dark matter lies in sub-micron black holes that outlast 10^8 cosmic ages

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [077-asteroid-mass-pbh-dark-matter-lies-in-sub-micron-black-holes-try1.lean](077-asteroid-mass-pbh-dark-matter-lies-in-sub-micron-black-holes-try1.lean)

## Result
Suppose all the dark matter is primordial black holes with masses between 1e17 g and 1e23 g. Then the whole dark-matter density sits in black holes that meet two conditions at once:
1. Each has a Schwarzschild radius below 10^-4 cm, which is smaller than a micron.
2. Each has a Hawking evaporation lifetime longer than 10^8 times the present age of the universe.

So under this hypothesis, all of the dark matter is held in horizons smaller than a bacterium. It is also stable against evaporation for at least a hundred million more Hubble times, and none of it is close to evaporating.

## How it follows from the hypothesis
1. **Size bound.** Take any mass M with M ≤ 1e23 g. Then 2GM ≤ 2G·1e23 ≈ 1.33e16. This is less than 10^-4·c² ≈ 8.99e16. Since r_s = 2GM/c², this gives r_s(M) < 10^-4 cm (`radius_small`).
2. **Lifetime bound.** Take any mass M with M ≥ 1e17 g. Then M³ ≥ 1e51 and π ≥ 3. So 5120πG²M³ ≥ 5120·3·G²·1e51 ≈ 6.84e40. This is more than 10^8·t_U·ħc⁴ ≈ 3.71e40. Dividing by ħc⁴ gives a lifetime greater than 10^8·t_U (`lifetime_long`).
3. Together, steps 1 and 2 show that the interval [1e17, 1e23] lies inside the set `darkSet` of masses with both properties.
4. **Lower bound.** By monotonicity of the measure and the Hypothesis, the PBH density in `darkSet` is at least the density in [1e17, 1e23], which equals ρ_DM.
5. **Upper bound.** The PBH density in `darkSet` is at most the total PBH density, and `pbh_le_DM` says that is at most ρ_DM.
6. The lower and upper bounds together give equality.

## Why the hypothesis is needed
Without the hypothesis, nothing forces any dark matter to be in black holes. In `emptyWorld` there are no PBHs, so the PBH density in `darkSet` is 0, but ρ_DM = 1. The Result therefore fails there. The equality is only reached because the hypothesis puts all of the dark matter in the asteroid-mass window, and the size and lifetime bounds then apply to every bit of it.

```lean
open MeasureTheory

/-- Masses whose black holes are smaller than a micron (1e-4 cm) and live longer
than 1e8 times the present age of the universe. -/
def darkSet : Set ℝ :=
  {M : ℝ | schwarzschildRadius M < 1 / 10 ^ 4 ∧ 10 ^ 8 * tUniverse < lifetime M}

/-- All of the dark matter density is held in sub-micron black holes that will
survive at least a hundred million more cosmic ages. -/
def Result (w : World) : Prop :=
  w.pbh darkSet = ENNReal.ofReal w.ρDM
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English describes `Result` correctly: the whole ρ_DM is in `darkSet`, which means r_s < 10⁻⁴ cm and lifetime > 10⁸·t_U. It adds two small things. "Smaller than a bacterium" is just decoration. "At least a hundred million *more* cosmic ages" overstates slightly, because `Result` bounds the total lifetime, not the time left. The time left is still more than (10⁸−1)·t_U, so I don't count this against MATCH.
- **FROM_WILD: NO.** All the work is two plain arithmetic facts about the interval [10¹⁷, 10²³] g: r_s(10²³ g) ≈ 1.5×10⁻⁵ cm, and τ(10¹⁷ g) ≈ 1.9×10⁸ t_U using the Lean formula. Together they show the interval sits inside `darkSet`. The physical claim, that PBHs are the dark matter, is used only to say "the measure lives on this interval". After that, monotonicity plus `pbh_le_DM` finish the proof. So `Result` just restates the hypothesis through the inclusion Icc ⊆ darkSet. It says nothing new about the world. The "why the hypothesis is needed" section only shows that the hypothesis is non-vacuous. It does not show the conclusion depends on anything physical.
- **Physics problem.** The 10⁸ factor depends on the photon-only lifetime 5120πG²M³/(ħc⁴), and the margin at 10¹⁷ g is only about 2×. Real Hawking lifetimes include all emitted species, which Page showed matters: neutrinos, gravitons, and e± near 10¹⁷ g. They are shorter by an order of magnitude or more, which gives roughly 10⁷ t_U at the lower edge (see the τ ≈ 1.98×10⁻³⁴ M³ f(M)⁻¹ yr fit). So the headline "outlast 10⁸ cosmic ages" is probably false at the lower edge with real physics. It holds only because the formula was idealised.
- **NOVELTY.** It's textbook that this window lies far above the ~5×10¹⁴ g evaporation threshold and that these black holes are microscopic, sub-micron in size. The lower edge of the window is set *by* evaporation limits. Searches turned up nothing new.
- **Verdict: discard.** The conclusion is a decorative relabelling of the hypothesis, already known, and its 10⁸ number comes from the idealised lifetime formula.

Sources:
- [arXiv:2406.03114](https://arxiv.org/abs/2406.03114) (Tinyakov: asteroid-mass window unconstrained; capture by stars)
- [arXiv:2606.23846](https://arxiv.org/pdf/2606.23846) (PBH review: evaporation sets the lower edge of the window, lensing the upper)
- [arXiv:2507.02396](https://arxiv.org/pdf/2507.02396) (black holes above ~10¹⁵ g live much longer than the universe; ~5×10¹⁴ g threshold)
- [arXiv:2503.19227](https://arxiv.org/pdf/2503.19227) (lifetime fit τ ≈ 1.98×10⁻³⁴ M³ f⁻¹ yr)
- [UNLV PBH notes](https://www.physics.unlv.edu/~jeffery/astro/black_hole/black_hole_primordial.html)
