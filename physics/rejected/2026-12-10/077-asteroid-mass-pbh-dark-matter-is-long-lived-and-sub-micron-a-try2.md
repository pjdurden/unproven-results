# Asteroid-mass PBH dark matter is long-lived and sub-micron: all of it outlasts 10^8 ages of the universe in holes smaller than 0.2 micrometres

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [077-asteroid-mass-pbh-dark-matter-is-long-lived-and-sub-micron-a-try2.lean](077-asteroid-mass-pbh-dark-matter-is-long-lived-and-sub-micron-a-try2.lean)

## Result
Suppose all of the dark matter is primordial black holes of 1e17 to 1e23 g. Then all of the dark-matter density, with no fraction missing, sits in black holes that meet both of these conditions:
1. Each hole's Hawking lifetime is at least 10^8 times the present age of the universe (10^8 × 4.35e17 s).
2. Each hole's Schwarzschild radius is below 2e-5 cm, which is 0.2 micrometres and smaller than a wavelength of visible light.

So matter made of evaporating black holes is still stable on timescales a hundred million times the cosmic age. Every lump of it is also microscopic: even the heaviest holes, with the mass of an asteroid, are smaller than a virus.

## How it follows from the hypothesis
1. **Lifetime bound.** The lifetime 5120 π G² M³ / (ħ c⁴) grows like M³. For M ≥ 1e17 g, use M³ ≥ (1e17)³ and π ≥ 3. That gives lifetime ≥ 15360 G² (1e17)³ / (ħ c⁴) ≈ 8.0e25 s, which is more than 10^8 · t_U ≈ 4.35e25 s. This is `lifetime_big`: an exact rational inequality, cleared of the denominator ħc⁴ and closed by `norm_num`, plus a monotonicity step.
2. **Size bound.** The Schwarzschild radius 2GM/c² is increasing in M. For M ≤ 1e23 g it is at most 2G·1e23/c² ≈ 1.48e-5 cm, which is below 2e-5 cm. This is `rs_small`.
3. Steps 1 and 2 together put the window [1e17, 1e23] inside the set `longLivedCompact` of masses that are both long-lived and compact. Monotonicity of the measure then gives ρDM = pbh(window) ≤ pbh(longLivedCompact). The equality ρDM = pbh(window) is the Hypothesis.
4. The axiom `pbh_le_DM` gives the other direction: pbh(longLivedCompact) ≤ pbh(ℝ) ≤ ρDM. So the two are equal.

## Why the hypothesis is needed
The World axioms alone allow three ways for Result to fail:
- **No PBHs.** `emptyWorld` has no black holes at all, so the long-lived compact set holds zero density while ρDM = 1. That is the `needs` witness.
- **Short-lived holes.** Hawking evaporation (`pbh_survive`) only removes holes whose lifetime is below one age of the universe. Without the Hypothesis, PBHs near the evaporation threshold (around 1.7e14 g) are allowed, and they would be gone within a few more cosmic ages.
- **Large holes.** Holes heavier than about 1.35e23 g are allowed and have Schwarzschild radii above 2e-5 cm.

What closes all three loopholes at once is the claim that the entire dark-matter density sits in the 1e17 to 1e23 g window, together with the cubic lifetime law and the linear radius law.

```lean
open MeasureTheory

/-- Masses (g) of black holes that survive at least 10^8 present ages of the
universe and whose Schwarzschild radius is below 2e-5 cm (0.2 micrometres). -/
def longLivedCompact : Set ℝ :=
  {M : ℝ | (10 : ℝ) ^ 8 * tUniverse ≤ lifetime M ∧ schwarzschildRadius M < 2 / (10 : ℝ) ^ 5}

/-- The whole dark-matter density is held in black holes that outlive 10^8 ages
of the universe and are smaller than 0.2 micrometres. -/
def Result (w : World) : Prop :=
  w.pbh longLivedCompact = ENNReal.ofReal w.ρDM
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The two numbered conditions in the English do match the Lean `Result`. The English then claims more than `Result` says:
  - "Smaller than a virus" is not in `Result`, and it is false. The bound allows radii up to about 148 nm, while many viruses are 20–100 nm (poliovirus is about 30 nm).
  - "Stable on timescales a hundred million times the cosmic age" reads as a physical claim. Lean only proves it for its own `lifetime` formula. That formula, 5120πG²M³/(ħc⁴), is the textbook photon-only estimate. It leaves out greybody factors and the extra particle species (neutrinos, gravitons, and e± near 1e17 g). Those make real holes evaporate roughly 25 times faster. The standard threshold is M* ≈ 5×10¹⁴ g, not the model's ≈1.7×10¹⁴ g. So a 1e17 g hole lasts about (1e17/5.3e14)³ ≈ 7×10⁶ ages of the universe, not ≥10⁸. Coogan et al. say "hundreds to several millions times the age of the universe" for this window. The 10⁸ headline is an artifact of the model.
  - "Smaller than a wavelength of visible light" is true but not part of `Result`. A "0.2 µm, sub-micron" description also misstates the range, which runs from about 1.5e-11 cm to 1.5e-5 cm.
- **From the wild part.** No. The proof only uses the hypothesis to place the dark-matter mass in the interval [1e17, 1e23]. It then checks two numbers at the ends of that interval, M³ at 1e17 and 2GM/c² at 1e23, and applies measure monotonicity. Nothing about PBHs *being* dark matter does any work. Any measure supported on that interval gives the same result, so this is a special case of the hypothesis plus arithmetic on the model's formulas. The "why the hypothesis is needed" section only shows that the mass-window restriction is needed, which is trivially true.
- **Novelty.** Known. Lifetime scaling ∝ M³, the evaporation threshold of about 5×10¹⁴ g, and the long lifetimes and sub-micron horizons of asteroid-mass PBHs all appear in the standard PBH literature. Search: "asteroid-mass primordial black holes Schwarzschild radius … Hawking lifetime". Relevant results:
  - [Coogan et al., arXiv:2010.04797](https://arxiv.org/abs/2010.04797) (lifetimes of hundreds to millions of ages of the universe)
  - [arXiv:2403.03839](https://arxiv.org/html/2403.03839v2) (window 1e17–1e23 g)
  - [arXiv:2103.02815](https://ar5iv.labs.arxiv.org/html/2103.02815) (M* ≈ 5.34e14 g)
  - [BlackHawk, arXiv:2012.12902](https://arxiv.org/pdf/2012.12902)
  
  One search summary gave about 1.5e-9 m for 1e23 g. That figure is wrong. Computing 2GM/c² directly gives 1.48e-7 m, which agrees with the Lean value of 1.48e-5 cm.
- **Verdict.** Not worth keeping. It is arithmetic on a simplified model, the wild part of the hypothesis is not used, and the English presents the model's 10⁸ figure as a physical fact.

Sources:
- https://arxiv.org/abs/2010.04797
- https://arxiv.org/html/2403.03839v2
- https://ar5iv.labs.arxiv.org/html/2103.02815
- https://arxiv.org/pdf/2012.12902
