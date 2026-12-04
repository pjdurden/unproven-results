# All-PBH dark matter consists of sub-micron black holes that outlive the universe by a factor above 10^7

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [077-all-pbh-dark-matter-consists-of-sub-micron-black-holes-that-try1.lean](077-all-pbh-dark-matter-consists-of-sub-micron-black-holes-that-try1.lean)

## Result
In any world where the hypothesis holds, all of the dark-matter density sits in black holes that meet two conditions at once:
1. Their Hawking evaporation lifetime is at least 10^25 s. That is more than 2 x 10^7 times the present age of the universe (4.35 x 10^17 s).
2. Their Schwarzschild radius is at most 10^-4 cm, which is one micron.

Formally, the PBH mass measure gives the set {M : 10^25 ≤ lifetime M ∧ r_s(M) ≤ 10^-4} the full value ρ_DM. In physical terms, this dark matter is stable over cosmological time, so it is not slowly evaporating into a Hawking-radiation signal today. Each object weighs as much as an asteroid but is smaller than a bacterium.

## How it follows from the hypothesis
1. **Lifetime bound.** For M ≥ 10^17 g we have M^3 ≥ 10^51 and π ≥ 3. So 5120 π G^2 M^3 ≥ 5120 · 3 · G^2 · 10^51. In CGS units this is at least 10^25 · ħ c^4, which gives lifetime M ≥ 10^25 s.
2. **Size bound.** For M ≤ 10^23 g we have 2 G M ≤ 2 G · 10^23 ≤ 10^-4 · c^2. So r_s(M) ≤ 10^-4 cm.
3. **Window inside the stable set.** Steps 1 and 2 show that the hypothesis window [10^17, 10^23] is a subset of the stable sub-micron set.
4. **Lower bound.** Because the measure is monotone, pbh(stable set) ≥ pbh(window). The hypothesis says pbh(window) = ρ_DM.
5. **Upper bound.** pbh(stable set) ≤ pbh(univ) ≤ ρ_DM, since PBHs cannot exceed the total dark matter.
6. **Conclusion.** By antisymmetry, pbh(stable set) = ρ_DM.

## Why the hypothesis is needed
Take the world with no PBHs (`emptyWorld`, with ρ_DM = 1). There the stable set has measure 0, not 1, so the Result fails. The axioms of `World` do not force any dark matter into black holes. The full density lands in objects that are both long-lived and sub-micron only because the hypothesis puts all dark matter in the asteroid-mass window.

```lean
/-- Black-hole masses whose Hawking lifetime is at least 1e25 s and whose
Schwarzschild radius is at most one micron (1e-4 cm). -/
def stableSet : Set ℝ :=
  {M : ℝ | (10 : ℝ) ^ 25 ≤ lifetime M ∧ schwarzschildRadius M ≤ 1 / 10 ^ 4}

/-- All of the dark matter density lies in sub-micron black holes that survive
at least 1e25 s. -/
def Result (w : World) : Prop :=
  w.pbh stableSet = ENNReal.ofReal w.ρDM
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH (NO).** The formal part of the English matches Result. Result says the PBH measure of {M : lifetime M ≥ 10^25 s ∧ r_s(M) ≤ 10^-4 cm} equals ρ_DM, and 10^25 / 4.35×10^17 ≈ 2.3×10^7, so "outlive the universe by a factor above 10^7" is correct. The English then claims more than Result does.
  - It says this dark matter "is not slowly evaporating into a Hawking-radiation signal today." Result does not say that, and it is physically wrong. A long lifetime does not mean no radiation is emitted now. The bottom of the window, around 10^17 g, is set by limits on the Hawking radiation such black holes emit today (gamma rays, e±, the 511 keV line). These black holes radiate detectably, which is why the window starts there.
  - "Weighs as much as an asteroid" and "smaller than a bacterium" are flavour, and the second is misleading. r_s ≤ 10^-4 cm is a very loose bound. The real radii are about 10^-11 to 10^-5 cm, which is atomic size or smaller, not just under a micron.
- **FROM_WILD (NO).** The proof turns the hypothesis's mass window into a lifetime bound and a radius bound with fixed constants and arithmetic. It then uses only measure monotonicity and the modelling axiom pbh(univ) ≤ ρ_DM. Nothing about dark matter being PBHs does any work beyond being a restatement: any measure concentrated on [10^17, 10^23] gives the same conclusion. The thresholds are also slack. 10^25 s sits about 4 orders of magnitude below the lifetime at 10^17 g. 10^-4 cm sits about 1 order of magnitude above r_s at 10^23 g, which is about 1.5×10^-5 cm. Those margins show the bounds were picked to be easy to prove, not tight. The emptyWorld counterexample only shows the hypothesis isn't vacuous. It doesn't show the hypothesis is used in a non-trivial way.
- **NOVELTY (KNOWN).** This is textbook material.
  - Lifetime scales as M^3, and black holes below about 5×10^14 g have evaporated by now, so the whole window is stable.
  - Reviews give the radii of black holes in the window as roughly 10^-3 to 0.1 Å, i.e. atomic scale or smaller.
  - Search used: "primordial black hole asteroid mass window 10^17 10^23 g Hawking lifetime Schwarzschild radius dark matter review."
  - Sources: [Tinyakov 2024, arXiv:2406.03114](https://arxiv.org/abs/2406.03114); [Ballesteros review, arXiv:2502.13332](https://arxiv.org/pdf/2502.13332); [Montero-Camacho et al. 2019, arXiv:1906.05950](https://arxiv.org/pdf/1906.05950); [2026 PBH review, arXiv:2601.06024](https://arxiv.org/pdf/2601.06024); [arXiv:2406.09483](https://arxiv.org/pdf/2406.09483).
- **Verdict:** Discard. Result is a unit conversion of the hypothesis, its English overclaims, and its content is already standard.
