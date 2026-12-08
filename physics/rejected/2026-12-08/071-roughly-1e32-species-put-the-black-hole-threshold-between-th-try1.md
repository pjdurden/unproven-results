# Roughly 1e32 species put the black hole threshold between the electroweak scale and LHC energy

- Hypothesis: #71 10^32 particle species weaken gravity ([file](../../hypotheses/071-10-32-particle-species-weaken-gravity.md), [Lean](../../formal/H071.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [071-roughly-1e32-species-put-the-black-hole-threshold-between-th-try1.lean](071-roughly-1e32-species-put-the-black-hole-threshold-between-th-try1.lean)

## Result
In every world that satisfies the species bound, if the number of gravitationally coupled species is within one order of magnitude of 1e32, then the microscopic black hole threshold is above the electroweak scale (246 GeV) and below the LHC collision energy (13.6 TeV):

246 GeV < bhThreshold < 13600 GeV.

So the hypothesis says more than "black holes form near a TeV". It says the threshold is above the electroweak physics that has already been tested, and also inside the energy range the LHC already reaches. That is why the absence of collider black holes puts this hypothesis under pressure.

## How it follows from the hypothesis
1. The black hole threshold equals the cutoff Λ (`bh_at_cutoff`). The species bound with M_P = 1.22e19 gives Λ² N = (1.22e19)² = 1.4884e38.
2. Lower bound. Suppose Λ² ≤ 246². The hypothesis gives N ≤ 1e33, so Λ² N ≤ 246² · 1e33 ≈ 6.05e37. That is less than 1.4884e38, which is a contradiction. So Λ² > 246².
3. Upper bound. Suppose Λ² ≥ 13600². The hypothesis gives N ≥ 1e31, so Λ² N ≥ 13600² · 1e31 ≈ 1.85e39. That is more than 1.4884e38, which is a contradiction. So Λ² < 13600².
4. Since Λ > 0, these bounds on squares carry over to Λ itself: 246 < Λ < 13600. Step 1 then turns this into the bound on the black hole threshold.

## Why the hypothesis is needed
Take a world with a single species (N = 1). The species bound then gives Λ = M_P = 1.22e19 GeV, and the black hole threshold is at the Planck scale, far above 13.6 TeV. So the Result fails. Only the claim of a huge number of species, about 1e32, pulls the threshold down into the window between 246 GeV and 13.6 TeV. Both ends of the hypothesis's range are used: the upper bound N ≤ 1e33 gives the lower edge of the window, and the lower bound N ≥ 1e31 gives the upper edge.

```lean
/-- The black hole threshold lies strictly above the electroweak scale (246 GeV)
and strictly below the LHC collision energy (13.6 TeV). -/
def Result (w : World) : Prop :=
  (246 : ℝ) < w.bhThreshold ∧ w.bhThreshold < 13600
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English describes Result correctly: for any World where the hypothesis holds, 246 GeV < bhThreshold < 13600 GeV. The extra prose about "pressure from the missing LHC black holes" is commentary, not a further formal claim. Two small caveats. First, 13.6 TeV is the total proton–proton collision energy, not the energy actually available in a single parton collision, so "inside the range the LHC already reaches" overstates things. Second, the window is much looser than what the setup implies. With N between 1e31 and 1e33 and M_P = 1.22e19, you get Λ = M_P/√N between about 386 GeV and about 3.86 TeV. Neither caveat is a mismatch.
- **FROM_WILD.** The answer is NO because Result just restates the hypothesis. The hypothesis text already says "the true scale of quantum gravity is near 1 TeV" and "microscopic black holes form near TeV energies." Result plugs the stated value of N into the modelling assumption Λ²N = M_P² and widens the resulting interval. The step bhThreshold = Λ is assumed directly (`bh_at_cutoff`). All the physics content is in the modelling axioms (the species bound plus BH threshold = cutoff). The wild part only supplies a number, and the result is one line of arithmetic from it. Showing that N = 1 fails only shows the number matters; it doesn't show anything new follows from it.
- **NOVELTY.** Dvali and Redi make this exact point: about 1e32 species bring the gravitational cutoff M_P/√N down to the TeV range, where the LHC could probe it and make micro black holes. Dvali's later paper works out the black hole thresholds in this picture.
- **Verdict:** not worth keeping. It is the hypothesis's own headline consequence, worked out with arithmetic.
- **Search:** "Dvali 10^32 species TeV black holes LHC species bound."

Sources:
- [arXiv:0710.4344 – Black Hole Bound on the Number of Species and Quantum Gravity at LHC](https://arxiv.org/pdf/0710.4344)
- [arXiv:0706.2050 – Black Holes and Large N Species Solution to the Hierarchy Problem](https://ar5iv.labs.arxiv.org/html/0706.2050)
- [arXiv:0806.3801 – Nature of Microscopic Black Holes and Gravity in Theories with Particle Species](https://ar5iv.labs.arxiv.org/html/0806.3801)
