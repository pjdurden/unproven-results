# About 1e32 species put the gravity cutoff between 1x and 16x the electroweak scale

- Hypothesis: #71 10^32 particle species weaken gravity ([file](../../hypotheses/071-10-32-particle-species-weaken-gravity.md), [Lean](../../formal/H071.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [071-about-1e32-species-put-the-gravity-cutoff-between-1x-and-16x-try1.lean](071-about-1e32-species-put-the-gravity-cutoff-between-1x-and-16x-try1.lean)

## Result
Take the electroweak scale to be v = 246 GeV, the Higgs vacuum expectation value. In any world where the hypothesis holds, the threshold for forming microscopic black holes (which equals the quantum-gravity cutoff) lies strictly above v and strictly below 16 v:

246 GeV < Λ < 3936 GeV.

The observed Planck/weak hierarchy is about 5 x 10^16. Under the hypothesis, the species count accounts for all of it, and only a "little hierarchy" of less than a factor of 16 is left between the weak scale and the true scale of gravity. The cutoff also cannot fall below the weak scale, so the Standard Model's symmetry-breaking scale stays inside the regime where gravity can be treated semiclassically.

## How it follows from the hypothesis
1. The species bound with M_P = 1.22 x 10^19 GeV gives Λ² · N = (122 x 10^17)² = 1.4884 x 10^38.
2. Lower bound. Suppose Λ² ≤ 246² = 60516. Using N ≤ 10^33 from the hypothesis, Λ² N ≤ 60516 x 10^33 = 6.05 x 10^37. That is less than 1.4884 x 10^38, which contradicts step 1. So Λ² > 60516.
3. Upper bound. Suppose Λ² ≥ (16 · 246)² = 15492096. Using N ≥ 10^31 from the hypothesis, Λ² N ≥ 1.549 x 10^38. That is more than 1.4884 x 10^38, which again contradicts step 1. So Λ² < 15492096.
4. Since Λ > 0, taking square roots gives 246 < Λ < 3936. The black-hole threshold equals Λ, so the result follows.

## Why the hypothesis is needed
With a single species (N = 1), the species bound gives Λ = M_P = 1.22 x 10^19 GeV. That is far above 16 v, so the result fails. The theorem `needs` shows this explicitly. The two-sided window comes from the two-sided bound on N: the upper bound N ≤ 10^33 keeps the cutoff above the weak scale, and the lower bound N ≥ 10^31 keeps it within a factor of 16 of it.

```lean
/-- The electroweak scale (Higgs vacuum expectation value), in GeV. -/
def ewScale : ℝ := 246

/-- The black-hole threshold (quantum-gravity cutoff) lies above the electroweak
scale but within a factor of 16 of it. -/
def Result (w : World) : Prop :=
  ewScale < w.bhThreshold ∧ w.bhThreshold < 16 * ewScale
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The headline claim ("about 1e32 species put the gravity cutoff between 1x and 16x the electroweak scale") says the same thing as `Result`: 246 < bhThreshold < 3936 GeV. Both bounds are strict, and both use v = 246 GeV. The prose adds commentary: the little hierarchy is under a factor of 16, and the SM symmetry-breaking scale stays in the semiclassical regime. That is only a reading of the same inequality, not an extra formal claim. Checking the endpoints: N = 1e33 gives Λ = 1.22e19/√1e33 ≈ 386 GeV, and N = 1e31 gives Λ ≈ 3858 GeV. So the window is just Λ = M_P/√N evaluated at the edges of the hypothesis's range, plus some slack. The factor 16 was picked to fit around those two numbers and has no physical meaning.
- **FROM_WILD: NO.** The result is a direct restatement of the hypothesis. The English hypothesis already says "so the true scale of quantum gravity is near 1 TeV", and `Result` only turns "near 1 TeV" into numbers. The derivation applies the modelling assumption `species_bound` (Λ²N = M_P²) to the hypothesis's interval for N and does arithmetic. `bh_at_cutoff` is another modelling assumption, set equal by definition, so the "microscopic black hole" wording adds nothing. The result needs the wild part only in the trivial way any restatement does: the conclusion is the claim's own headline, rewritten as an inequality.
- **NOVELTY: KNOWN.** Dvali (0706.2050) and Dvali–Redi (0710.4344) state this exact chain: N ≈ 10^32 species, so the cutoff is M_P/√N ≈ TeV, so quantum gravity and micro black holes become reachable at the LHC. The "little hierarchy" phrasing and the comparison with the weak scale are the papers' own motivation, since they offer this as a solution to the hierarchy problem. Search run: "Dvali Redi 10^32 species black holes TeV gravity cutoff hierarchy problem".
- **Physics quibbles (hostile referee).** (a) The model uses M_P = 1.22e19 GeV, the non-reduced Planck mass. With the reduced Planck mass (2.4e18 GeV) the window moves down by about 5×, which puts the N = 1e33 end at about 76 GeV, below v. So the lower bound "cutoff above the weak scale" depends on convention and is not robust. (b) The species bound is an inequality, Λ ≤ M_P/√N, but it is modelled as an equality. That is a modelling choice, not something derived. (c) Under the hypothesis's own "Status" line, collider searches already push the cutoff above roughly 10 TeV for the relevant scenarios. That puts it in tension with the upper end of the window (< 3.9 TeV), so the result is arguably already disfavoured empirically.
- **Verdict.** It's a numerical restatement of the source paper's headline, so it isn't worth keeping.

Sources:
- [Dvali, Black Holes and Large N Species Solution to the Hierarchy Problem (arXiv:0706.2050)](https://www.arxiv.org/abs/0706.2050)
- [Dvali & Redi, Black Hole Bound on the Number of Species and Quantum Gravity at LHC (arXiv:0710.4344)](https://web3.arxiv.org/abs/0710.4344)
- [Dvali & Gomez, Nature of Microscopic Black Holes and Gravity in Theories with Particle Species (arXiv:0806.3801)](https://ar5iv.labs.arxiv.org/html/0806.3801)
