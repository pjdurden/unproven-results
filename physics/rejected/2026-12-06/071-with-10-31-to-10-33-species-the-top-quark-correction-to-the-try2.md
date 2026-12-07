# With 10^31 to 10^33 species, the top-quark correction to the Higgs mass² is under 40 m_H²

- Hypothesis: #71 10^32 particle species weaken gravity ([file](../../hypotheses/071-10-32-particle-species-weaken-gravity.md), [Lean](../../formal/H071.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [071-with-10-31-to-10-33-species-the-top-quark-correction-to-the-try2.lean](071-with-10-31-to-10-33-species-the-top-quark-correction-to-the-try2.lean)

## Result

The largest quantum correction to the Higgs mass comes from the top-quark loop. Cut off at the quantum-gravity scale Λ, it is δm_H² = 3 y_t² Λ² / (8π²). Take y_t = 1, which is a slight overestimate of the top Yukawa, and m_H = 125 GeV. If at least 10^31 species couple to gravity, then

δm_H² < 40 m_H².

So cancelling the top-loop correction needs fine-tuning of at most about 1 part in 40. With N = 1 the same correction is more than 10^31 times m_H².

## How it follows from the hypothesis

1. The species bound with M_P = 1.22·10^19 GeV gives Λ² · N = (122·10^17)².
2. The hypothesis gives N ≥ 10^31. So Λ² · 10^31 ≤ Λ² · N = (122·10^17)², which means Λ² ≤ 1.4884·10^7 GeV² (Λ ≲ 3.86 TeV).
3. From π > 3 we get π² > 9, so 8π² > 72 > 0.
4. Multiply out the division: δm_H² < 40·125² is the same as 3Λ² < 625000 · 8π². The left side is at most 3 · 1.4884·10^7 = 4.4652·10^7. The right side is more than 625000 · 72 = 4.5·10^7. So the inequality holds. The margin is about 1 percent, so the lower edge of the hypothesis, N ≥ 10^31, is what makes it work.

## Why the hypothesis is needed

With one species (N = 1), the cutoff is the full Planck mass, Λ = 1.22·10^19 GeV. Since π ≤ 4 gives 8π² ≤ 128, the correction is at least 3·(1.22·10^19)²/128, about 3.5·10^36 GeV². That is far above 40 m_H² = 625000 GeV², so the Result fails. The species count is what turns the Planck-scale tuning into tuning of order ten.

```lean
/-- Higgs boson mass, in GeV. -/
def higgsMass : ℝ := 125

/-- Top-quark Yukawa coupling, rounded up to 1. -/
def topYukawa : ℝ := 1

/-- One-loop top-quark correction to the Higgs mass squared, cut off at the
quantum-gravity scale: `3 y_t^2 Λ^2 / (8 π^2)`, in GeV². -/
def topLoopShift (w : World) : ℝ :=
  3 * topYukawa ^ 2 * w.cutoff ^ 2 / (8 * Real.pi ^ 2)

/-- The top-loop correction to the Higgs mass squared is less than 40 times
the Higgs mass squared (fine-tuning no worse than about 1 in 40). -/
def Result (w : World) : Prop :=
  topLoopShift w < 40 * higgsMass ^ 2
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES: **Match.** The Result is a single inequality, 3y_t²Λ²/(8π²) < 40·m_H², with y_t = 1 and m_H = 125. The English says the same thing under the hypothesis. The extra remark about N = 1 matches the separate counterexample and claims nothing more. The phrase "fine-tuning no worse than about 1 in 40" is just a reading of the inequality.

**From the wild part.** The result does depend on the wild claim. Only the lower bound N ≥ 10^31 is used, and the margin is about 1%. With N = 1 the result fails by roughly 31 orders of magnitude. So this is not a decorative use of the hypothesis. Still, the content is thin:
- The species bound is a modelling assumption. Combined with N ≥ 10^31, it gives Λ ≲ 3.9 TeV. The rest is the standard one-loop estimate plus arithmetic.
- The threshold of 40 seems picked to pass just barely at N = 10^31. At the central value N = 10^32 the bound would be about 4, which shows how much the number depends on that choice.
- Taking y_t = 1 and a hard cutoff with no O(1) factor makes the "1 in 40" figure an order-of-magnitude statement dressed up as precise.

**Novelty.** This is not new. It is the stated motivation of the source paper. Dvali (0706.2050), "Black Holes and Large N Species Solution to the Hierarchy Problem", presents N ~ 10^32 as a way to bring the cutoff down to about 1 TeV. That cuts off the quadratic divergences in the Higgs mass and so "solves" the hierarchy problem. Dvali–Redi (0710.4344) and "Phenomenology of 10^32 Dark Sectors" (0905.1709) say the same: N ~ 10^32 "automatically lowers the cutoff to M_* ~ TeV, explaining the quantum stability of the hierarchy". The formal result just restates the hypothesis's own selling point with numbers attached.

Verdict: not worth keeping as a novel result. It is correct and does depend on the hypothesis, but it is the textbook motivation for the hypothesis, with a threshold tuned to pass.

Searches run: "Dvali large N species solution to the hierarchy problem Higgs naturalness cutoff TeV".

Sources:
- [arXiv:0706.2050, Dvali, Black Holes and Large N Species Solution to the Hierarchy Problem](https://arxiv.org/abs/0706.2050)
- [arXiv:0710.4344, Dvali & Redi](https://web3.arxiv.org/abs/0710.4344)
- [arXiv:0905.1709, Phenomenology of 10^32 Dark Sectors](https://arxiv.org/pdf/0905.1709)
- [arXiv:1607.06821, Nnaturalness (a related but distinct idea)](https://arxiv.org/pdf/1607.06821)
