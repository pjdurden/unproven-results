# All dark matter would sit in sub-micron black holes that outlive 10^8 cosmic ages

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [077-all-dark-matter-would-sit-in-sub-micron-black-holes-that-out-try1.lean](077-all-dark-matter-would-sit-in-sub-micron-black-holes-that-out-try1.lean)

## Result
Take any world where the hypothesis holds. Then all of the dark-matter density is held in black holes that have both of these properties:

- **Long lifetime:** each one's Hawking evaporation lifetime is at least 10^8 times the present age of the universe.
- **Small size:** each one's Schwarzschild radius is below 10^-4 cm, which is one micron.

So the dark matter would be stable over any timescale that matters in cosmology. Every dark-matter object would be a black hole smaller than a bacterium.

## How it follows from the hypothesis
1. **Lifetime bound.** The Hawking lifetime grows like M^3. For M ≥ 10^17 g it is at least 10^8 times the present age, about 4.35·10^25 s.
   - The proof clears the denominator ħc^4 and uses 3 ≤ π.
   - It uses M^3 ≥ (10^17)^3.
   - It checks one exact rational inequality: 10^8 · t_U · ħc^4 ≤ 5120 · G^2 · 10^51 · 3. With these constants the two sides are about 3.7·10^40 and 6.8·10^40.
2. **Radius bound.** The Schwarzschild radius 2GM/c^2 grows linearly with M. For M ≤ 10^23 g it is at most about 1.5·10^-5 cm, which is below 10^-4 cm.
3. **The window lies inside the target set.** Call S the set of masses that have both properties. By steps 1 and 2, every mass in [10^17, 10^23] g lies in S. So the PBH density in S is at least the density in the window. By the hypothesis, that is the full dark-matter density.
4. **Upper bound.** The PBH density in S is at most the total PBH density. The World axiom `pbh_le_DM` caps that total at the dark-matter density.
5. **Conclusion.** The lower bound from step 3 and the upper bound from step 4 give equality.

## Why the hypothesis is needed
Take the PBH-free world, where the dark matter is something other than black holes. There the PBH density in S is zero, not ρDM, so the Result fails. Without the hypothesis, nothing forces the dark matter to be long-lived or small.

```lean
/-- PBH masses that will survive at least 10^8 present ages of the universe
and have a Schwarzschild radius below one micron. -/
def stableMicroSet : Set ℝ :=
  {M : ℝ | (10 : ℝ) ^ 8 * tUniverse ≤ lifetime M ∧ schwarzschildRadius M < 1 / (10 : ℝ) ^ 4}

/-- All dark matter is in black holes outliving 10^8 cosmic ages and smaller than a micron. -/
def Result (w : World) : Prop :=
  w.pbh stableMicroSet = ENNReal.ofReal w.ρDM
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English says what `Result` says: all of ρDM sits in PBHs whose Hawking lifetime is at least 10^8 · t_U and whose r_s is below 10⁻⁴ cm. Two lines go further, as rhetoric rather than as claims in the Result: "stable over any timescale that matters" and "smaller than a bacterium". There is also a physics problem. The `lifetime` formula, 5120πG²M³/(ħc⁴), is the textbook photon-only estimate. Real emission includes neutrinos, gravitons and, near 10^17 g, electrons, so true lifetimes are noticeably shorter. My own estimate puts the formula's value at 10^17 g at about 1.9·10^8 t_U, just above the 10^8 threshold. The headline "10^8 cosmic ages" therefore depends on the simplified model. With realistic emission it could fall below 10^8 at the bottom of the window. The literature puts lifetimes for this mass range at "hundreds to several millions times the age of the universe" (arXiv 2403.03839), well under 10^8. I still answer YES because the English describes the Lean `Result` accurately.
- **FROM_WILD.** NO. The Result only shrinks the target set. The window [10^17, 10^23] g lies inside `stableMicroSet`, which follows from two inequalities between fixed constants: lifetime grows like M³ and r_s grows linearly in M. Measure monotonicity and the `pbh_le_DM` axiom then give equality. The wild content, that dark matter *is* PBHs, is passed through unchanged. Nothing new is derived from it; the only work is arithmetic on constants and monotonicity, so the Result is the hypothesis restated with a looser label. The "why the hypothesis is needed" argument (a PBH-free world fails) only shows that the Result requires PBHs to exist. It does not show the Result uses anything interesting about them.
- **NOVELTY.** KNOWN. This is standard background. The known threshold is M* ≈ 5×10^14 g: a black hole of about that mass would be evaporating today, so anything above ~10^17 g survives far longer than the current age (arXiv 2010.04797, 2012.12902). The literature states lifetimes for the asteroid-mass window directly (2403.03839). Plugging into r_s = 2GM/c² for sizes is a textbook calculation, and the sizes are routinely quoted as microscopic.
- Search: "asteroid-mass primordial black holes 1e17 1e23 g Schwarzschild radius lifetime much longer than age of universe".
- Verdict: not worth keeping. It is a trivial corollary, its specific 10^8 factor depends on the model, and the content is textbook.

Sources:
- [arXiv 2010.04797](https://arxiv.org/abs/2010.04797)
- [How open is the asteroid-mass PBH window? (2403.03839)](https://arxiv.org/html/2403.03839v2)
- [BlackHawk (2012.12902)](https://arxiv.org/pdf/2012.12902)
- [Navigating the asteroid field (2103.02815)](https://ar5iv.labs.arxiv.org/html/2103.02815)
- [arXiv 2102.06714](https://www.arxiv.org/pdf/2102.06714)
