# About 1e32 species make the top-quark correction to the Higgs mass between 1/5 and 40 times the Higgs mass squared

- Hypothesis: #71 10^32 particle species weaken gravity ([file](../../hypotheses/071-10-32-particle-species-weaken-gravity.md), [Lean](../../formal/H071.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [071-about-1e32-species-make-the-top-quark-correction-to-the-higg-try3.lean](071-about-1e32-species-make-the-top-quark-correction-to-the-higg-try3.lean)

## Result
Take the one-loop top-quark correction to the Higgs mass squared, cut off at the scale where quantum gravity takes over: δm_h² = 3 y_t² Λ² / (8π²), with y_t = 1 and m_h = 125 GeV. If the number of gravitationally coupled species is between 1e31 and 1e33, then

  m_h²/5 < δm_h² < 40 m_h².

So the electroweak hierarchy problem shrinks to a fine-tuning of at most about 1 part in 40. The correction is also not negligible, because it is more than a fifth of m_h². With few species, the same correction would be about 1e34 times m_h².

## How it follows from the hypothesis
1. The species bound with M_P = 1.22e19 GeV gives Λ²·N = 1.4884e38 GeV².
2. Since N ≤ 1e33, Λ²·1e33 ≥ Λ²·N = 1.4884e38, so Λ² ≥ 148840 GeV².
3. Since N ≥ 1e31, Λ²·1e31 ≤ Λ²·N = 1.4884e38, so Λ² ≤ 1.4884e7 GeV².
4. From 3 < π ≤ 4 we get 9 < π² ≤ 16.
5. Upper bound: 3Λ² ≤ 4.4652e7 < 4.5e7 < 5e6·π² = 40·125²·8π², so δm_h² < 40 m_h².
6. Lower bound: (125²/5)·8π² = 25000π² ≤ 4e5 < 446520 ≤ 3Λ², so δm_h² > m_h²/5.

## Why the hypothesis is needed
Each side of the window uses a different side of the hypothesis. The upper bound on the tuning needs N ≥ 1e31, and the lower bound needs N ≤ 1e33. In a world with a single species, Λ is the Planck mass and δm_h² is about 3e34 times m_h², so Result fails. The `needs` theorem proves exactly this, using the frozen `mkWorld 1`.

```lean
/-- Higgs boson mass, in GeV. -/
def higgsMass : ℝ := 125

/-- One-loop top-quark correction to the Higgs mass squared, with top Yukawa
coupling 1, cut off at the quantum-gravity scale: `3 Λ^2 / (8 π^2)`, in GeV^2. -/
def topLoop (w : World) : ℝ := 3 * w.cutoff ^ 2 / (8 * Real.pi ^ 2)

/-- The top-loop correction to the Higgs mass squared is comparable to `m_h^2`:
more than a fifth of it and less than forty times it. -/
def Result (w : World) : Prop :=
  higgsMass ^ 2 / 5 < topLoop w ∧ topLoop w < 40 * higgsMass ^ 2
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The Lean `Result` only says m_h²/5 < 3Λ²/(8π²) < 40·m_h² with y_t = 1 and m_h = 125. The English claims more than that. First, it says "the electroweak hierarchy problem shrinks to a fine-tuning of at most about 1 part in 40." That is an interpretation, and the theorem does not formalise it. Second, it says that with few species the correction "would be about 1e34 times m_h²", and elsewhere "about 3e34 times". Both numbers are wrong. For N = 1, Λ² = 1.4884e38 GeV², so δm_h² = 3Λ²/(8π²) ≈ 5.66e36 GeV². Dividing by m_h² = 15625 GeV² gives about 3.6e32, not 1e34 or 3e34. So the English makes a false quantitative claim that the formal statement does not contain.
- **FROM_WILD:** This is just a rescaling of "Λ is near a TeV," which the hypothesis entry already states as its consequence. The species bound fixes Λ² = M_P²/N, so N in [1e31, 1e33] gives Λ between about 386 GeV and 3.86 TeV. Multiplying Λ² by 3/(8π²) and comparing with 125² is arithmetic. The window "1/5 to 40" looks chosen to fit that range (the top end is about 36·m_h² and the bottom end about 0.36·m_h²). It adds no physics beyond the cutoff value. It is also a restatement of the hypothesis's own motivation: the title of the source paper is literally "Large N Species Solution to the Hierarchy Problem." The "derived" result is the reason the hypothesis was proposed, so it is not a new consequence of it.
- **Physics caveats:**
  - The N = 1e33 end gives Λ ≈ 386 GeV, which the LHC's searches for black holes and quantum-gravity effects have already excluded. Within the window, the hypothesis's own "Status" line rules out the region near the lower bound.
  - Setting y_t = 1, using a hard cutoff, and leaving out the log(N) correction to the species bound that Dvali notes make the "1/5" and "40" factors more precise than the model deserves.
- **NOVELTY:** Known. Dvali's 0706.2050 presents large-N species explicitly as a solution to the gauge hierarchy problem, with Λ ~ TeV and phenomenology to be probed at the LHC. 0710.4344 gives the N ≈ 1e32 version. The Résonaances blog post "Drowning the hierarchy problem" (2007) also discusses it.
- **Verdict:** Not worth keeping. It is a known restatement plus arithmetic, and the English carries an incorrect figure.

Sources:
- [arXiv:0706.2050 – Black Holes and Large N Species Solution to the Hierarchy Problem](https://arxiv.org/abs/0706.2050)
- [ar5iv 0706.2050](https://ar5iv.labs.arxiv.org/html/0706.2050)
- [arXiv:0710.4344](https://pdf.arxiv.org/pdf/0710.4344)
- [arXiv:0806.3801](https://arxiv.org/pdf/0806.3801)
- [Résonaances: Drowning the hierarchy problem](https://resonaances.blogspot.com/2007/09/drowning-hierarchy-problem.html?m=1)
