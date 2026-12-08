# About 1e32 species would make gravity-induced proton decay take less than a nanosecond

- Hypothesis: #71 10^32 particle species weaken gravity ([file](../../hypotheses/071-10-32-particle-species-weaken-gravity.md), [Lean](../../formal/H071.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [071-about-1e32-species-would-make-gravity-induced-proton-decay-t-try2.lean](071-about-1e32-species-would-make-gravity-induced-proton-decay-t-try2.lean)

## Result
Suppose baryon-number-violating effects of quantum gravity are suppressed only by the true gravitational cutoff Λ. This is the generic expectation for operators of dimension 6, which give a decay rate of order m_p^5/Λ^4. The proton lifetime is then about τ = ħ Λ^4 / m_p^5, with ħ = 6.582e-25 GeV·s and m_p = 0.938 GeV. The Result says that under the hypothesis this lifetime is shorter than 10^-9 seconds. The measured lower bound is over 10^34 years. So if about 1e32 species exist, gravity must exactly respect baryon number (or some symmetry must protect the proton). Without that, matter could not be stable.

## How it follows from the hypothesis
1. From the species bound and M_P = 1.22e19 GeV: Λ²·N = 1.4884e38.
2. The hypothesis gives N ≥ 10^31. Since Λ² ≥ 0, Λ²·10^31 ≤ Λ²·N = 1.4884e38, so Λ² ≤ 1.4884e7 GeV² (lemma `cutoff_sq_le`). No square roots are needed.
3. Squaring this inequality, which is allowed because both sides are nonnegative: Λ^4 ≤ (1.4884e7)² ≈ 2.215e14 GeV^4.
4. Then τ = ħΛ^4/m_p^5 ≤ 6.582e-25 · 2.215e14 / 0.7259 ≈ 2.0e-10 s, which is below 10^-9 s. In the proof this is done by clearing the positive denominator m_p^5 and using linear arithmetic.

## Why the hypothesis is needed
With N = 1 (an ordinary world with no hidden species), the cutoff is the full Planck mass, 1.22e19 GeV. The same estimate then gives τ ≈ 6.582e-25 · (1.22e19)^4 / 0.726 ≈ 2e52 s. That is far longer than 10^-9 s, so the Result fails (`needs`). The Result is only true because the 1e32 species pull the cutoff down to the TeV range. Ordinary Planck suppression would make the proton effectively stable.

```lean
/-- Reduced Planck constant in GeV·s. -/
def hbarGeVs : ℝ := 6582 / 10 ^ 28

/-- Proton mass in GeV. -/
def protonMass : ℝ := 938 / 1000

/-- Lifetime estimate (seconds) for proton decay induced by baryon-violating
dimension-6 operators suppressed by the gravitational cutoff: ħ Λ^4 / m_p^5. -/
def gravProtonLifetime (w : World) : ℝ :=
  hbarGeVs * w.cutoff ^ 4 / protonMass ^ 5

/-- Gravity-induced proton decay would happen in under one nanosecond. -/
def Result (w : World) : Prop :=
  gravProtonLifetime w < 1 / 10 ^ 9
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **MATCH.** `Result` says only that ħΛ⁴/m_p⁵ < 10⁻⁹ s. "About 1e32" corresponds to the hypothesis window 10³¹ ≤ N ≤ 10³³. The proof uses only the lower bound, so the lifetime claim holds for the whole window. The constants check out: ħ = 6.582e-25 GeV·s, m_p = 0.938 GeV, M_P = 1.22e19 GeV, and τ ≲ 2e-10 s. Two caveats:
  - The prose goes further than the formal claim. "Gravity must exactly respect baryon number" and "matter could not be stable" are commentary that the Lean statement does not contain. They are reasonable glosses, though.
  - The lifetime formula τ = ħΛ⁴/m_p⁵ is an ad hoc, O(1)-free estimate that sits inside `Result`. It has no hadronic matrix element, no coupling factors, and no phase space. The Lean result is only as good as that definition. The margin is about 5×, so O(1) coefficients don't matter, but the physics is assumed, not derived.
- **FROM_WILD.** The dependence on the wild input is real. N ≥ 10³¹, through the species bound, forces Λ ≲ 3.9 TeV, which forces τ ≲ 2e-10 s. With N = 1 you get τ ~ 10⁵² s, so the hypothesis is doing work. Hostile caveat: this is a one-line substitution. The hypothesis already says "Λ near 1 TeV", and the Result plugs that Λ into a textbook dimension-6 estimate. It is not a restatement, but it is about the shallowest real use possible.
- **NOVELTY: KNOWN.** This is the standard proton-decay problem of TeV-scale gravity:
  - Adams, Kane, Mbonye & Perry, "Proton decay, black holes, and large extra dimensions" (hep-ph/0009154), covers decay through virtual black holes at a TeV gravity scale.
  - The extra-dimension literature (e.g. hep-ph/0404096, 0907.3074) states explicitly that M* ~ 1 TeV gives τ ~ 10⁻¹² s, which is "clearly inconsistent", and that discrete gauge symmetries are needed.
  - Dvali's own species paper (0706.2050) says gravity must break global U(1)_B down to a Z_N subgroup.
  - 0905.1709 (TeV gravity with many Standard Model copies) suppresses proton decay by gauging diagonal baryon number.

  The large-N species version is the same estimate with Λ = M_P/√N.
- **Verdict:** the Lean model is correct, but the content is a well-known, near-trivial consequence. Not worth keeping as a new result.

Sources: [0706.2050](https://www.arxiv.org/abs/0706.2050), [0710.4344](https://web3.arxiv.org/abs/0710.4344), [0905.1709](https://ar5iv.labs.arxiv.org/html/0905.1709), [hep-ph/0009154](https://ar5iv.labs.arxiv.org/html/hep-ph/0009154), [hep-ph/0404096](https://arxiv.org/pdf/hep-ph/0404096), [0907.3074](https://arxiv.org/pdf/0907.3074), [hep-ph/0104152](https://arxiv.org/pdf/hep-ph/0104152)
