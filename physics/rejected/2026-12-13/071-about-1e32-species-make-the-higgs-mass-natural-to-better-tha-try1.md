# About 1e32 species make the Higgs mass natural to better than 1 part in 10

- Hypothesis: #71 10^32 particle species weaken gravity ([file](../../hypotheses/071-10-32-particle-species-weaken-gravity.md), [Lean](../../formal/H071.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [071-about-1e32-species-make-the-higgs-mass-natural-to-better-tha-try1.lean](071-about-1e32-species-make-the-higgs-mass-natural-to-better-tha-try1.lean)

## Result
In any world that satisfies the hypothesis, the cutoff squared is no more than ten times 16π² m_H², with m_H = 125 GeV:

Λ² ≤ 10 · 16π² · m_H²

The size of a one-loop quadratic correction to the Higgs mass is about Λ²/(16π²). The tuning measure Λ²/(16π² m_H²) is the ratio of that correction to m_H². The result says this measure is at most 10. So the hypothesis implies the electroweak hierarchy problem goes away: no cancellation finer than about 1 in 10 is needed. In fact the bound works out to roughly 6.6.

## How it follows from the hypothesis
1. The hypothesis gives N ≥ 1e31. Since Λ² ≥ 0, this gives Λ² · 1e31 ≤ Λ² · N.
2. The species bound, with M_P = 1.22e19 GeV substituted, says Λ² · N = (1.22e19)² ≈ 1.4884e38.
3. Combining steps 1 and 2 gives Λ² ≤ 1.4884e7 GeV², which means Λ ≲ 3.86 TeV.
4. Mathlib proves π > 3, so π² > 9. This gives 10 · 16π² · 125² > 2.25e7 GeV².
5. Since 1.4884e7 < 2.25e7, the result follows. Viewed this way, it is a linear inequality in the atoms Λ² and π².

## Why the hypothesis is needed
Take a world with a single species, N = 1. Then Λ = M_P = 1.22e19 GeV, and Λ² ≈ 1.5e38. Using π ≤ 4, the right-hand side is at most 10 · 16 · 16 · 15625 = 4e7. So the Result fails, by about 30 orders of magnitude. Only a very large species count pulls the cutoff down far enough. This is the usual hierarchy problem, and the hypothesis is exactly what removes it.

```lean
/-- Higgs mass in GeV. -/
def higgsMass : ℝ := 125

/-- Naturalness: the one-loop quadratic Higgs correction `Λ^2/(16π^2)` is at most
ten times `m_H^2`, i.e. tuning milder than 1 part in 10. -/
def Result (w : World) : Prop :=
  w.cutoff ^ 2 ≤ 10 * (16 * Real.pi ^ 2 * higgsMass ^ 2)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The Lean Result is just a numerical bound: Λ² ≤ 10·16π²·m_H². The English claim says more than that. It says the Higgs mass is "natural" and that "the hierarchy problem goes away." Those are physics conclusions. A coefficient-1 one-loop estimate does not establish them, because real naturalness depends on the top-loop coefficient (about 3y_t²/8π²), on what Λ means physically, and on other factors. The English also says "better than 1 part in 10," which is a strict inequality, but Result uses ≤. And the stated "roughly 6.6" is wrong: 1.4884e7 / (16π²·125²) = 1.4884e7 / 2.467e6 ≈ 6.0. On the strict standard, that is not a match.
- **FROM_WILD.** The proof does use N ≥ 1e31, and N = 1 breaks the result. But the Result is only the hypothesis's own conclusion ("the true scale of quantum gravity is near 1 TeV") written out with numbers. Combine N ≥ 1e31 with the species-bound modelling assumption and you get Λ ≲ 3.86 TeV. The proof then compares that to a threshold defined in the Result itself (about 4.97 TeV). Nothing is derived beyond Λ ~ TeV, which the hypothesis already states. It is a restatement or trivial corollary, so the answer is NO.
- **NOVELTY.** This is the published purpose of the source paper. Dvali's arXiv:0706.2050 is titled "Black Holes and Large N Species Solution to the Hierarchy Problem." It proposes N ~ 10^32 so that Λ = M_P/√N sits at the TeV scale. Dvali–Redi (arXiv:0710.4344) say outright that the black hole bound forces the species to the weak scale, "hence providing a stable hierarchy." Search: "Dvali large N species solution to the hierarchy problem 10^32 species."
- **Verdict:** not worth keeping. It restates the source paper's motivation, and the English overclaims and has a numerical slip.

Sources:
- [arXiv:0706.2050 – Black Holes and Large N Species Solution to the Hierarchy Problem](https://www.arxiv.org/abs/0706.2050)
- [ar5iv 0706.2050](https://ar5iv.labs.arxiv.org/html/0706.2050)
- [arXiv:0710.4344 – Dvali & Redi](https://web3.arxiv.org/abs/0710.4344)
- [arXiv:0712.3170 – Strong CP with 10^32 SM copies](https://www.arxiv.org/abs/0712.3170)
