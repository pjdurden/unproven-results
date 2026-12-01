# About 1e32 species put the gravity cutoff within a factor of 16 of the electroweak scale

- Hypothesis: #71 10^32 particle species weaken gravity ([file](../../hypotheses/071-10-32-particle-species-weaken-gravity.md), [Lean](../../formal/H071.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [071-about-1e32-species-put-the-gravity-cutoff-within-a-factor-of-try1.lean](071-about-1e32-species-put-the-gravity-cutoff-within-a-factor-of-try1.lean)

## Result
If the hypothesis holds, the cutoff Λ for quantum gravity is above the Higgs vacuum expectation value v = 246 GeV and below 16 v = 3936 GeV. Without extra species, gravity and the electroweak scale are about 5·10^16 apart. With roughly 1e32 species, the true gap between them is a factor between 1 and 16. The bound applies on both sides, so the hierarchy problem goes away: gravity cannot become strong below the electroweak scale, and it cannot stay weak much above it.

## How it follows from the hypothesis
1. Substitute the Planck mass into the species bound: Λ² N = (1.22·10^19)² = 1.4884·10^38 GeV².
2. Lower side. Suppose Λ ≤ 246. Since Λ > 0, Λ² ≤ 246² = 60516. With N ≤ 10^33, this gives Λ² N ≤ 6.0516·10^37, which is less than 1.4884·10^38. That contradicts step 1, so Λ > 246.
3. Upper side. Suppose Λ ≥ 3936. Then Λ² ≥ 3936² = 15492096. With N ≥ 10^31, this gives Λ² N ≥ 1.549·10^38, which is more than 1.4884·10^38. That also contradicts step 1, so Λ < 3936.
4. The two limits together give 246 < Λ < 16·246.

## Why the hypothesis is needed
Take a world with one species (N = 1). The species bound then forces Λ = M_P ≈ 1.22·10^19 GeV, which is far above 3936 GeV, so the Result fails. The usual large hierarchy between gravity and the electroweak scale only shrinks to a factor of order ten when there are close to 1e32 species. The upper limit needs N ≥ 10^31, and the lower limit needs N ≤ 10^33.

```lean
/-- Higgs vacuum expectation value (electroweak scale), in GeV. -/
def higgsVev : ℝ := 246

/-- The quantum-gravity cutoff sits above the electroweak scale but within a
factor of 16 of it: no large hierarchy between gravity and electroweak physics. -/
def Result (w : World) : Prop :=
  higgsVev < w.cutoff ∧ w.cutoff < 16 * higgsVev
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The headline matches Result, which says 246 < Λ < 3936 GeV. The body says more than that. It claims "the hierarchy problem goes away" and that gravity "cannot stay weak much above" the electroweak scale. Result is only a numerical interval for Λ. It says nothing about the hierarchy problem, naturalness or stability. Also, the hierarchy hasn't disappeared. It has moved into the unexplained number N ≈ 10^32, which equals (M_P/v)² up to O(1) factors. That extra claim fails strict matching.
- **FROM_WILD:** This is just the hypothesis rewritten. The modelling assumption Λ = M_P/√N turns N ∈ [10^31, 10^33] directly into Λ ∈ [~386, ~3858] GeV. The English hypothesis already says this ("so the true scale of quantum gravity is near 1 TeV"). Comparing the result to v = 246 GeV is decorative. The window [246, 3936] is a loose box chosen around a range the hypothesis already fixes. The proof needs only arithmetic and the species bound. It shows nothing that isn't already in "N ~ 10^32 ⇒ Λ ~ TeV".
- **NOVELTY:** This is the main point of the source papers. Dvali–Redi (arXiv:0706.2050) presents N ≈ 10^32 explicitly as a solution to the hierarchy problem, with Λ_G ≈ M_P/√N ~ TeV. Dvali (0710.4344) and the "10^32 dark sectors" paper (0905.1709) say the same thing, the latter as M_P²/TeV² = 10^32.
- **Verdict:** Not worth keeping. The result is a numerical restatement of the hypothesis that adds a bigger claim than it proves, and the source literature already states it.
- Search: "Dvali 10^32 species hierarchy problem gravity cutoff TeV".

Sources:
- [Black Holes and Large N Species Solution to the Hierarchy Problem (0706.2050)](https://ar5iv.labs.arxiv.org/html/0706.2050)
- [Black Hole Bound on the Number of Species and Quantum Gravity at LHC (0710.4344)](https://arxiv.org/pdf/0710.4344)
- [Phenomenology of 10^32 Dark Sectors (0905.1709)](https://arxiv.org/pdf/0905.1709)
- [Gravity Cutoff in Theories with Large Numbers of Species (0804.0769)](https://ar5iv.labs.arxiv.org/html/0804.0769)
