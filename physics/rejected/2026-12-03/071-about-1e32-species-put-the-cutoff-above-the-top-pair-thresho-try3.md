# About 1e32 species put the cutoff above the top-pair threshold and keep the top-loop Higgs correction under 40 m_h^2

- Hypothesis: #71 10^32 particle species weaken gravity ([file](../../hypotheses/071-10-32-particle-species-weaken-gravity.md), [Lean](../../formal/H071.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [071-about-1e32-species-put-the-cutoff-above-the-top-pair-thresho-try3.lean](071-about-1e32-species-put-the-cutoff-above-the-top-pair-thresho-try3.lean)

## Result

Take a world with Dvali's species bound and observed Planck mass M_P = 1.22e19 GeV. If roughly 1e32 species couple to gravity, two things hold:

1. **The cutoff is above the top-pair threshold.** The quantum-gravity cutoff Λ is larger than 2 m_t = 346 GeV. So the Higgs, W, Z, top quark and top-pair production all sit inside the range where the low-energy theory is valid.
2. **The Higgs needs only mild tuning.** The one-loop top-quark correction to the Higgs mass squared, δm_h² = 3 y_t² Λ² / (8π²) with y_t = 1, is at most 40 m_h², where m_h = 125 GeV. So the observed Higgs mass needs tuning of at most about 1 part in 40.

In other words, the hierarchy problem shrinks to a mild tuning while the gravity cutoff stays above every Standard Model mass threshold up to top pairs.

## How it follows from the hypothesis

1. **Bounds on Λ².** The species bound with M_P = 122e17 gives Λ² N = 1.4884e38. Multiply each bound on N by Λ² ≥ 0:
   - N ≤ 1e33 gives 1.4884e38 ≤ 1e33 Λ², so Λ² ≥ 148840.
   - N ≥ 1e31 gives 1e31 Λ² ≤ 1.4884e38, so Λ² ≤ 1.4884e7.
   
   This is lemma `cutoff_sq_bounds`.
2. **Λ is above 346 GeV.** Λ is positive. If Λ ≤ 346, then Λ² ≤ 346² = 119716, which is below 148840. So Λ > 346 = 2 m_t.
3. **The top-loop correction is small.** π > 3 gives π² > 9. Clearing the positive denominator 8π², the claim becomes 3Λ² ≤ 40 · 125² · 8π². The left side is at most 3 · 1.4884e7 = 4.4652e7. The right side is more than 625000 · 72 = 4.5e7.

## Why the hypothesis is needed

With a single species (N = 1), the cutoff is the Planck mass, 1.22e19 GeV. The top-loop correction is then about 3 · 1.49e38 / (8π²). Since π ≤ 4, 8π² ≤ 128, so the bound 40 m_h² · 8π² is at most 8e7. That is far below 4.47e38, so part 2 fails. This is the usual hierarchy problem, with tuning of about 1 part in 1e34 to 1e36.

The lower end of the hypothesis (N ≥ 1e31) is what keeps Λ small enough for mild tuning. The upper end (N ≤ 1e33) is what keeps Λ above the top-pair threshold. Ordinary gravity with a few species gives neither result.

```lean
/-- top Yukawa coupling (taken as 1) -/
def topYukawa : ℝ := 1

/-- observed Higgs mass, GeV -/
def higgsMass : ℝ := 125

/-- top quark mass, GeV -/
def topMass : ℝ := 173

/-- one-loop top-quark correction to the Higgs mass squared with cutoff `Λ` -/
def topLoopShift (Λ : ℝ) : ℝ := 3 * topYukawa ^ 2 * Λ ^ 2 / (8 * Real.pi ^ 2)

/-- The gravity cutoff lies above the top-pair threshold, and the top-loop
correction to the Higgs mass squared is at most 40 times its observed value. -/
def Result (w : World) : Prop :=
  2 * topMass < w.cutoff ∧ topLoopShift w.cutoff ≤ 40 * higgsMass ^ 2
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim and `Result` say the same two things: Λ > 2m_t = 346 GeV, and 3y_t²Λ²/(8π²) ≤ 40·m_h² with y_t = 1, m_h = 125 GeV and m_t = 173 GeV. The English adds some readings that are not in the formal statement: "W, Z, Higgs inside the range where the EFT is valid", "tuning of about 1 in 40" and "the hierarchy problem shrinks". These are commentary on the result, not stronger claims, so I count it as a match. One caveat: "1 part in 40" counts only the one-loop top term. It ignores gauge and Higgs loops, logarithmic corrections, and the fact that a species cutoff is only an O(1) estimate.
- **FROM_WILD, answered NO.** In a narrow sense the result does depend on the hypothesis: it fails when N = 1. But under the modelling assumption Λ²N = M_P², the condition N ∈ [1e31, 1e33] is just Λ ∈ [~386 GeV, ~3.86 TeV] written another way. That TeV-scale Λ is already stated in the hypothesis itself ("this puts Λ near 1 TeV"). Everything the result adds is (a) comparing Λ with the number 346, and (b) plugging Λ into the textbook quadratic-divergence formula for the top loop. So `Result` is a numerical repackaging of the hypothesis's own consequence, not a new consequence of the wild claim.
- **The constant 40 was picked to just fit.** At the top of the range, Λ_max² = 1.4884e7 gives δm_h² ≈ 5.66e5 GeV², against 40·m_h² = 6.25e5 GeV². The constant 2m_t similarly sits just below Λ_min ≈ 386 GeV. Choosing thresholds to fit the interval is a sign that the result has no content beyond the interval.
- **NOVELTY.** A TeV species cutoff that removes the Higgs quadratic divergence is the main point of Dvali's paper "Black Holes and Large N Species Solution to the Hierarchy Problem" (arXiv:0706.2050). Its title and abstract frame the 10^32 species as the solution to the gauge hierarchy problem, with the cutoff "around TeV" so that a weak-scale Higgs mass is natural. Dvali–Redi (0710.4344) and Dvali–Gomez (0806.3801) restate this, including the TeV bound giving N ≲ 10^32. The "mild tuning" conclusion is exactly what the source papers were written to show, so nothing here is new.
- **Search run:** "Dvali large N species solution to the hierarchy problem 10^32 species TeV cutoff Higgs naturalness".
- **Verdict:** don't keep it.

Sources:
- [arXiv:0706.2050 – Black Holes and Large N Species Solution to the Hierarchy Problem](https://www.arxiv.org/abs/0706.2050)
- [arXiv:0710.4344](https://web3.arxiv.org/abs/0710.4344)
- [arXiv:0806.3801 – Nature of Microscopic Black Holes and Gravity in Theories with Particle Species](https://arxiv.org/pdf/0806.3801)
- [arXiv:0905.1709](https://ar5iv.labs.arxiv.org/html/0905.1709)
