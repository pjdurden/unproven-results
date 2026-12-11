# About 1e32 species put the gravity cutoff within a factor of 3 to 32 of the Higgs mass (squared ratio between 9 and 1000)

- Hypothesis: #71 10^32 particle species weaken gravity ([file](../../hypotheses/071-10-32-particle-species-weaken-gravity.md), [Lean](../../formal/H071.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [071-about-1e32-species-put-the-gravity-cutoff-within-a-factor-of-try2.lean](071-about-1e32-species-put-the-gravity-cutoff-within-a-factor-of-try2.lean)

## Result
Take the Higgs mass to be m_h = 125 GeV. In every world that satisfies the hypothesis, the squared ratio of the quantum-gravity cutoff to the Higgs mass obeys

9 < Λ² / m_h² < 1000.

Taking square roots, Λ is between 3 and about 31.6 times the Higgs mass.

Physical reading: if gravity's cutoff Λ is what sets the size of the quadratic corrections to the Higgs mass, then Λ²/m_h² is the usual measure of fine-tuning. The hypothesis then makes the Higgs mass tuned to better than one part in 1000. In a world with only a few species, the same quantity is about 10³⁴. The Lean statement contains only the two-sided bound on Λ²/m_h². The fine-tuning reading is an interpretation and is not part of the model.

## How it follows from the hypothesis
1. The species bound together with M_P = 1.22·10¹⁹ GeV gives Λ²·N = (122·10¹⁷)² = 1.4884·10³⁸ GeV².
2. Λ² ≥ 0, so multiplying the hypothesis bounds 10³¹ ≤ N ≤ 10³³ by Λ² gives Λ²·10³¹ ≤ Λ²·N ≤ Λ²·10³³.
3. The lower bound on N (10³¹ ≤ N) together with step 1 gives Λ² ≤ 1.4884·10⁷ GeV². This is below 1000·125² = 1.5625·10⁷ GeV², so Λ²/m_h² < 1000.
4. The upper bound on N (N ≤ 10³³) together with step 1 gives Λ² ≥ 1.4884·10⁵ GeV². This is above 9·125² = 140625 GeV², so Λ²/m_h² > 9.
5. Both bounds on N are needed: the lower one for the upper limit on the ratio, and the upper one for the lower limit. For N = 10³² the ratio is about 95.

## Why the hypothesis is needed
A world with a single species (N = 1) satisfies every modelling assumption. There the cutoff equals the Planck mass, 1.22·10¹⁹ GeV, and Λ²/m_h² ≈ 9.5·10³³, far above 1000. So the bound fails without the wild claim. More generally, the ratio equals 9.526·10³³ / N. Any N much below 10³¹ breaks the upper bound, and any N much above 10³³ breaks the lower bound.

```lean
/-- Higgs boson mass in GeV. -/
def higgsMass : ℝ := 125

/-- Squared ratio of the gravity cutoff to the Higgs mass: the size of the
quadratic Higgs-mass correction from the cutoff, in units of the Higgs mass squared. -/
def tuning (w : World) : ℝ := w.cutoff ^ 2 / higgsMass ^ 2

def Result (w : World) : Prop := 9 < tuning w ∧ tuning w < 1000
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim and Result agree: Λ/m_h lies between 3 and 31.6, and "3 to 32" is a fair rounding. The fine-tuning reading ("tuned to better than one part in 1000") goes beyond what Result says, but the write-up labels it as an interpretation that is not part of the model. So I accept the match, though it is close to an overstatement.
- **FROM_WILD.** Result does depend on the bounds 1e31 ≤ N ≤ 1e33; the N=1 counterexample shows that. But the dependence is just a change of units. The species bound is a modelling assumption, and with it the hypothesis already says Λ ∈ [M_P/√1e33, M_P/√1e31] ≈ [386 GeV, 3.86 TeV]. Result divides that interval, squared, by the constant 125² and checks that it fits inside (9, 1000). That is a restatement of the hypothesis's own claim that "Λ is near 1 TeV", now measured in Higgs-mass units instead of GeV. The ratio 9.5e33/N is a fixed function of N, so any window on N gives some window on the ratio. Nothing physical is gained, and the chosen endpoints 9 and 1000 are just loose enough to contain the interval. I count this as a restatement or a trivial rescaling, so the answer is NO.
- **NOVELTY.** That N ~ 1e32 species lowers the gravity cutoff to about a TeV and so makes the Higgs mass natural is the explicit purpose of the source paper. Its title is "Large N Species Solution to the Hierarchy Problem", and it says N ~ 10^32 "automatically lower[s] the cutoff to M* ~ TeV, thus explaining the quantum stability of the hierarchy between the weak and the Planck scales." Putting the result as a tuning ratio Λ²/m_h² ~ 10² is the standard way to state that argument. Nothing new here.
- **Verdict:** don't keep it.
- **Search:** "Dvali 10^32 species hierarchy problem cutoff TeV Higgs mass naturalness". Sources:
  - [arXiv:0706.2050](https://arxiv.org/abs/0706.2050)
  - [arXiv:0710.4344](https://ar5iv.labs.arxiv.org/html/0710.4344)
  - [arXiv:0804.0769](https://ar5iv.labs.arxiv.org/html/0804.0769)
  - [arXiv:0905.1709](https://arxiv.org/pdf/0905.1709)
  - [arXiv:2105.08411](https://arxiv.org/pdf/2105.08411)
