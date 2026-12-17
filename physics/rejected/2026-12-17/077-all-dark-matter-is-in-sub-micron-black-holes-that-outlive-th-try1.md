# All dark matter is in sub-micron black holes that outlive the universe's present age by a factor of 10^8

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [077-all-dark-matter-is-in-sub-micron-black-holes-that-outlive-th-try1.lean](077-all-dark-matter-is-in-sub-micron-black-holes-that-outlive-th-try1.lean)

## Result
In any world where the hypothesis holds, the whole dark-matter density sits in black holes that meet two conditions at once:
1. Each hole's Hawking evaporation lifetime is at least 10^8 times the present age of the universe (4.35 × 10^17 s).
2. Each hole's Schwarzschild radius is at most 10^-4 cm, which is one micron.

In Lean: the PBH measure of the set {M | 10^8 · t_U ≤ lifetime M and r_s(M) ≤ 10^-4 cm} equals ρ_DM.

So the hypothesis says two things about dark matter. First, it is effectively permanent: Hawking radiation will not remove it for at least 10^8 Hubble times. Second, every piece of it has a horizon smaller than a bacterium. Both are statements about evaporation physics and horizon size, not about a mass range.

## How it follows from the hypothesis
1. Lifetime bound (`life_big`). The Hawking lifetime grows like M^3. For M ≥ 10^17 g, use π ≥ 3 and M^3 ≥ 10^51. Then 5120 π G² M³ ≥ 10^8 · t_U · ħ c⁴. In numbers that is about 6.8 × 10^40 ≥ 3.7 × 10^40, so lifetime(M) ≥ 10^8 · t_U.
2. Radius bound (`rs_small`). The radius r_s = 2GM/c² grows linearly in M. For M ≤ 10^23 g, 2GM ≤ 1.33 × 10^16, while 10^-4 · c² ≈ 8.99 × 10^16. So r_s ≤ 10^-4 cm.
3. Steps 1 and 2 show that the window [10^17, 10^23] is a subset of the target set T. Measures are monotone, so pbh(T) ≥ pbh(window). The hypothesis says pbh(window) = ρ_DM.
4. In the other direction, pbh(T) ≤ pbh(ℝ) ≤ ρ_DM, because PBHs are part of the dark matter.
5. Antisymmetry gives pbh(T) = ρ_DM.

## Why the hypothesis is needed
In `emptyWorld` there are no PBHs, so pbh(T) = 0. That is not ρ_DM = 1, so the Result fails. A world whose dark matter is in stellar-mass holes would fail it too, because their horizons are kilometres wide.

The World axioms only guarantee that surviving holes outlive the present age once. They give no factor of 10^8 and no bound on the radius. The result also needs the full dark-matter density to sit inside the window. A world with some PBHs in the window and the rest of the dark matter elsewhere would not give pbh(T) = ρ_DM.

```lean
open MeasureTheory

/-- All of the dark matter lies in black holes whose Hawking lifetime exceeds
10^8 times the present age of the universe and whose Schwarzschild radius is at
most one micron (10^-4 cm). -/
def Result (w : World) : Prop :=
  w.pbh {M : ℝ | (10 : ℝ) ^ 8 * tUniverse ≤ lifetime M ∧
      schwarzschildRadius M ≤ 1 / (10 : ℝ) ^ 4} = ENNReal.ofReal w.ρDM
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English headline and items 1–2 say what `Result` says: the PBH measure of {M | 10^8·t_U ≤ lifetime M ∧ r_s(M) ≤ 10^-4 cm} equals ρ_DM. One sentence overclaims, though: "Both are statements about evaporation physics and horizon size, not about a mass range." That's false inside this model. `lifetime` grows like M³ and `schwarzschildRadius` is linear in M, so for M > 0 the target set is just a wider mass interval, about [8×10^16 g, 6.7×10^23 g]. M ≤ 0 is excluded because there the lifetime is ≤ 0. The formal statement still matches, so MATCH is YES, but that sentence should be cut.
- **Not from the wild part.** The proof only shows that the window [1e17, 1e23] sits inside a slightly larger interval T. Measure monotonicity and the `pbh_le_DM` axiom then finish it. That is plain numerical arithmetic on two monotone functions, followed by "all mass in A and A ⊆ T, so all mass in T." The physical content of the hypothesis, that PBHs make up all the DM, passes through unchanged. Only the interval gets relabelled. So the Result is a weakening and restatement of the hypothesis in different units, which counts as NO by the stated rule. No result needs the wild claim to hold.
- **Physics caveat.** The 10^8 factor comes from the photon-only, single-species lifetime 5120πG²M³/(ħc⁴). That gives about 8×10^25 s at 10^17 g, roughly 1.9×10^8 t_U, so the margin is thin. Realistic lifetimes include all emitted species (Page/MacGibbon f(M) factors). With those, the evaporation threshold is ≈5×10^14 g, and a 10^17 g hole lasts about (200)³ ≈ 10^7 t_U. On that estimate the "10^8 Hubble times" claim probably fails at the bottom of the window. The figure is an artifact of the idealised model, not a physical statement.
- **Novelty.** It is standard knowledge that asteroid-mass PBHs are stable, outliving the universe by large factors, and have sub-micron horizons, about 1.5×10^-11 to 1.5×10^-7 cm, from r_s = 2GM/c². The literature describes their lifetimes as hundreds to millions of times the age of the universe. That is consistent with the caveat above and is smaller than the claimed 10^8.
- **Verdict.** Don't keep it. It's a unit conversion of the hypothesis, it's well known, and the headline number depends on an oversimplified lifetime formula.

Sources:
- [arXiv:2010.04797](https://arxiv.org/abs/2010.04797)
- [How open is the asteroid-mass PBH window? (arXiv:2403.03839)](https://arxiv.org/html/2403.03839v2)
- [Navigating the asteroid field (arXiv:2103.02815)](https://ar5iv.labs.arxiv.org/html/2103.02815)
- [BlackHawk (arXiv:2012.12902)](https://arxiv.org/pdf/2012.12902)
- [arXiv:2605.26204](https://arxiv.org/pdf/2605.26204.pdf)
