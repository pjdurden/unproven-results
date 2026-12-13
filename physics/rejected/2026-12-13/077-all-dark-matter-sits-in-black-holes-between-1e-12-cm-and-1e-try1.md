# All dark matter sits in black holes between 1e-12 cm and 1e-4 cm across

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [077-all-dark-matter-sits-in-black-holes-between-1e-12-cm-and-1e-try1.lean](077-all-dark-matter-sits-in-black-holes-between-1e-12-cm-and-1e-try1.lean)

## Result
If the hypothesis holds, the dark-matter density equals the mass density of black holes whose Schwarzschild radius is between 10^-12 cm and 10^-4 cm. 10^-12 cm is about the radius of an atomic nucleus, and 10^-4 cm is one micron. So the dark matter would be made of horizons larger than a nucleus and smaller than a bacterium. Black holes outside that size range would hold no dark-matter mass.

## How it follows from the hypothesis
1. With the constants as defined, the Schwarzschild radius is linear in mass: r_s(M) = M · 13348 / (8988004 · 10^25) cm.
2. For 10^17 g ≤ M ≤ 10^23 g, this gives about 1.49 · 10^-11 cm ≤ r_s ≤ 1.49 · 10^-5 cm. So every mass in the hypothesis window has a radius in [10^-12, 10^-4] cm. As sets, the mass interval is contained in the radius window.
3. Measures are monotone, so the PBH density in the radius window is at least the PBH density in the mass window. By the hypothesis, that is the full dark-matter density ρDM.
4. The PBH density in the radius window is also at most the total PBH density. By `pbh_le_DM`, that total is at most ρDM.
5. Antisymmetry of ≤ gives equality.

## Why the hypothesis is needed
In the world with no PBHs (`emptyWorld`), the black-hole density in the radius window is 0 while ρDM = 1, so the Result fails. The axioms of `World` only give an upper bound on the PBH density. The lower bound, that all of ρDM is in this size range, comes only from the claim that the dark matter is entirely asteroid-mass black holes.

```lean
/-- Masses (g) of black holes whose Schwarzschild radius lies between
1e-12 cm (about a nuclear radius) and 1e-4 cm (one micron). -/
def sizeWindow : Set ℝ :=
  {M : ℝ | (1 : ℝ) / 10 ^ 12 ≤ schwarzschildRadius M ∧
    schwarzschildRadius M ≤ (1 : ℝ) / 10 ^ 4}

/-- All of the dark-matter density is held in black holes whose horizons are
larger than a nucleus and smaller than a micron. -/
def Result (w : World) : Prop :=
  w.pbh sizeWindow = ENNReal.ofReal w.ρDM
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The English claim doesn't quite match Result, in two ways.
- **Radius vs. diameter.** The headline says the black holes are "between 1e-12 cm and 1e-4 cm across," which reads as a diameter. Result bounds the Schwarzschild *radius*. The diameters (about 3e-11 to 3e-5 cm) still fall inside the window, so the claim is not false, but it says something different from what was formalized.
- **An extra statement.** "Black holes outside that size range would hold no dark-matter mass" is not in `Result`. It follows only when you combine Result with `pbh_le_DM` and additivity of the measure. The phrase "bigger than a nucleus" is also loose: 1e-12 cm is a lower bound on the window, and every actual mass in the window gives at least 1.5e-11 cm.

**FROM_WILD.** Result is just the hypothesis converted into other units.
- The hypothesis puts all of ρDM in PBHs with masses in [1e17, 1e23] g. Result puts it in PBHs whose radius r_s = 2GM/c² lies in [1e-12, 1e-4] cm.
- The mass window maps to about [1.5e-11, 1.5e-5] cm. The radius window is a slightly wider box around that, picked so the inclusion holds.
- The proof is: monotonicity of the measure, plus `pbh_le_DM`, plus antisymmetry of ≤. That uses no physics beyond the textbook formula r_s = 2GM/c².
- So Result is a weakened restatement of the hypothesis. It is a special case of a general fact: any measure-preserving relabelling of the mass axis carries the hypothesis along with it.
- The Hawking-evaporation axiom, the `lifetime` function and ħ play no part. They only decorate the World structure.
- The claimed consequence adds no new physical content and makes no testable prediction beyond the original mass window.

**NOVELTY.** Converting the asteroid-mass window into Schwarzschild radii is standard review material.
- Ballesteros's review gives r_s between 1e-3 Å and 0.1 Å for this window, i.e. about 1e-11 to 1e-9 cm.
- Loeb (2409.09081) compares PBH Schwarzschild radii with nuclear and atomic sizes.
- The window itself (1e17–1e23 g) is standard; see Montero-Camacho et al. 1906.05950.
- My own check: a 1e23 g hole has r_s ≈ 1.5e-5 cm ≈ 0.15 µm.
- Searched: "asteroid-mass primordial black holes dark matter Schwarzschild radius size 10^17 to 10^23 g atomic nucleus micron".
- Sources:
  - [Ballesteros review, arXiv 2502.13332](https://arxiv.org/pdf/2502.13332)
  - [Loeb, arXiv 2409.09081](https://arxiv.org/html/2409.09081v4)
  - [Montero-Camacho et al., arXiv 1906.05950](https://arxiv.org/pdf/1906.05950)
  - [UNLV PBH notes](https://www.physics.unlv.edu/%7Ejeffery/astro/black_hole/black_hole_primordial.html)

**Verdict: don't keep it.**
