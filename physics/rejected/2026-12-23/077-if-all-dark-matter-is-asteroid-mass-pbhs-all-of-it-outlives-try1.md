# If all dark matter is asteroid-mass PBHs, all of it outlives the universe 10^8 times over, with horizons below 0.2 micron

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [077-if-all-dark-matter-is-asteroid-mass-pbhs-all-of-it-outlives-try1.lean](077-if-all-dark-matter-is-asteroid-mass-pbhs-all-of-it-outlives-try1.lean)

## Result
In any world where the hypothesis holds, the PBHs that carry the whole dark-matter density all meet two conditions:

1. Each one has a Hawking evaporation lifetime of at least 10^8 times the present age of the universe.
2. Each one has a Schwarzschild radius of at most 2e-5 cm (0.2 micron, about the size of a virus).

So the dark matter cannot measurably decay through Hawking radiation on any time scale that matters in cosmology. Its horizons are also far too small to see directly.

## How it follows from the hypothesis
1. **The lifetime grows with mass.** The lifetime is a positive constant times M^3, so it increases with M. Any hole with M ≥ 1e17 g lives at least as long as a hole of exactly 1e17 g.
2. **The 1e17 g lifetime is huge.** With π > 3 and the CGS constants, a 1e17 g hole lives at least 10^8 × tUniverse. The actual ratio is about 1.9 × 10^8.
3. **The horizon size grows with mass.** The Schwarzschild radius is linear and increasing in M. So M ≤ 1e23 g gives a radius no larger than the 1e23 g value, about 1.48e-5 cm, which is below 1/50000 cm.
4. **The window sits inside the target set.** By steps 1 to 3, every mass in [1e17, 1e23] lies in `longLivedCompact`, the set of masses that are both long-lived and compact.
5. **Squeeze to equality.** Monotonicity of the measure plus the hypothesis give pbh(longLivedCompact) ≥ pbh(window) = ρDM. The axiom that PBHs make up at most all of the dark matter gives pbh(longLivedCompact) ≤ pbh(univ) ≤ ρDM. Together these force pbh(longLivedCompact) = ρDM.

## Why the hypothesis is needed
The model allows worlds where PBHs are only a small part of the dark matter, or none of it. In the world with no PBHs, the density of long-lived compact PBHs is 0, not ρDM, so the Result fails.

More generally, the survival axiom only removes holes that live less than the age of the universe. A world full of 1e16 g holes passes that axiom, but those holes last only about 2e5 ages of the universe. The hypothesis's lower bound of 1e17 g is what raises the guarantee to 10^8 ages of the universe. Its upper bound of 1e23 g is what caps the horizon size.

```lean
/-- PBH masses (g) whose Hawking lifetime is at least 10^8 times the present age of
the universe and whose Schwarzschild radius is at most 2e-5 cm. -/
def longLivedCompact : Set ℝ :=
  {M : ℝ | (10 : ℝ) ^ 8 * tUniverse ≤ lifetime M ∧ schwarzschildRadius M ≤ 1 / 50000}

/-- The entire dark-matter density sits in long-lived, sub-micron-horizon PBHs. -/
def Result (w : World) : Prop :=
  w.pbh longLivedCompact = ENNReal.ofReal w.ρDM
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** Result only says that pbh(longLivedCompact) = ρDM, where longLivedCompact means lifetime ≥ 10^8·tUniverse and r_s ≤ 2e-5 cm under the photon-only formula the model hard-codes, τ = 5120πG²M³/(ħc⁴). The English goes further in three ways:
  - It says the dark matter "cannot measurably decay through Hawking radiation on any time scale that matters in cosmology." That is false as physics. Hawking emission from holes around 1e17 g (gamma rays, the 511 keV line, e± fluxes) is exactly what sets the *lower* edge of the window. Those holes don't need to evaporate to be seen radiating.
  - "Outlives the universe 10^8 times over" depends on the toy formula, which leaves out greybody factors and extra particle species. With the standard M* ≈ 5e14 g, a 1e17 g hole lasts about (200)³ ≈ 8e6 ages of the universe, not ≥1e8. The 10^8 figure is a modelling artifact presented as physics.
  - "Far too small to see directly" is extra commentary that Result doesn't contain. Also, "below 0.2 micron" is strict while Result's bound is ≤.
- **FROM_WILD.** Result is a direct weakening of Hypothesis. Plugging in the constants shows that [1e17, 1e23] ⊆ longLivedCompact, because τ ∝ M³ and r_s ∝ M are both monotone. Monotonicity of the measure plus the `pbh_le_DM` axiom then gives the equality. So the hypothesis only supplies a mass interval, and everything else is arithmetic on CGS constants. Any other interval inside the target set would give the same theorem. Nothing here touches the physical content of "PBHs are all the dark matter." This is a restatement with relabelled bounds.
- **NOVELTY.** Textbook material. The τ ∝ M³ scaling, the ~5e14 g threshold for holes evaporating today, the 1e17 to 1e22/23 g window bounded below by Hawking-radiation limits, and r_s ≈ 1.5e-5 cm at 1e23 g all appear in standard reviews:
  - Search: "primordial black hole lifetime 5e14 g evaporating today asteroid mass window 1e17 g Hawking radiation constraints"
  - [Carr et al. 2006.02838 / review](https://www.arxiv.org/pdf/2102.06714)
  - [How open is the asteroid-mass PBH window? (2403.03839)](https://arxiv.org/html/2403.03839v2)
  - [2402.17823](https://www.arxiv.org/pdf/2402.17823)
  - [SciPost Phys. 17, 032](https://scipost.org/SciPostPhys.17.2.032/pdf)
  - [Hawking signatures from PBHs transiting the solar system (2506.14041)](https://arxiv.org/pdf/2506.14041)
- **Verdict: not worth keeping.** It is an arithmetic corollary of the window's endpoints, and the English overclaims in a way that contradicts the observational basis of the window itself.
