# About 1e32 species fix the Higgs hierarchy problem but leave the cosmological constant problem almost untouched

- Hypothesis: #71 10^32 particle species weaken gravity ([file](../../hypotheses/071-10-32-particle-species-weaken-gravity.md), [Lean](../../formal/H071.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [071-about-1e32-species-fix-the-higgs-hierarchy-problem-but-leave-try3.lean](071-about-1e32-species-fix-the-higgs-hierarchy-problem-but-leave-try3.lean)

## Result
Take any world in the hypothesis window (10^31 ≤ N ≤ 10^33) and use the species-bound cutoff Λ. Two standard one-loop naturalness estimates then give opposite answers.

1. **Higgs mass (natural).** The top-loop shift to the Higgs mass squared is δm_H² = 3Λ²/(8π²), with the top Yukawa set to 1. This shift is at most 100 m_H², with m_H = 125 GeV. So the Higgs mass needs tuning of no worse than about 1 part in 100.
2. **Vacuum energy (still unnatural).** The vacuum-energy shift is ρ = Λ⁴/(16π²). This is at least 10^54 times the observed dark-energy density, taken as 2.6e-47 GeV⁴. So the cosmological constant still needs tuning of at least 1 part in 10^54.

The two halves use opposite ends of the window. The lower bound on N tames the Higgs. The upper bound on N stops the vacuum energy from being tamed too.

## How it follows from the hypothesis
1. Substitute M_P = 1.22e19 GeV into the species bound: Λ²·N = 1.4884e38 GeV².
2. Multiply N ≥ 10^31 by Λ² ≥ 0. This gives Λ²·10^31 ≤ Λ²·N, so Λ² ≤ 1.4884e7 GeV².
3. Multiply N ≤ 10^33 by Λ² ≥ 0. This gives Λ² ≥ 1.4884e5 GeV².
4. From 3 < π < 4: 9 < π² ≤ 16.
5. Higgs part: 3Λ²/(8π²) ≤ 3Λ²/72 ≤ 6.2e5 GeV². This is below 100·125² = 1.5625e6 GeV².
6. Vacuum part: Λ⁴ = (Λ²)² ≥ (1.4884e5)² ≈ 2.2e10 GeV⁴. Dividing by 16π² ≤ 256 gives ρ ≥ 8.6e7 GeV⁴. This is at least 10^54 · 2.6e-47 GeV⁴ = 2.6e7 GeV⁴.

## Why the hypothesis is needed
With N = 1 the cutoff is the Planck mass. The top-loop shift is then about 5.6e36 GeV², roughly 10^32 times larger than 100 m_H². The Higgs half fails, and this is the usual hierarchy problem.

The second half also depends on the window. It fails for very large N, for example N = 10^100. There Λ⁴ falls below the observed vacuum energy, so species would remove the cosmological constant problem too.

Only the specific window of about 1e32 species gives both a natural Higgs and an unnatural cosmological constant.

```lean
/-- Higgs boson mass in GeV. -/
def higgsMass : ℝ := 125

/-- One-loop top-quark shift of the Higgs mass squared (top Yukawa set to 1),
cut off at the quantum-gravity scale, in GeV^2. -/
def topLoopShift (w : World) : ℝ := 3 * w.cutoff ^ 2 / (8 * Real.pi ^ 2)

/-- One-loop vacuum-energy shift cut off at the quantum-gravity scale, in GeV^4. -/
def vacuumShift (w : World) : ℝ := w.cutoff ^ 4 / (16 * Real.pi ^ 2)

/-- Observed dark-energy density, in GeV^4. -/
def observedVacuumEnergy : ℝ := 26 / 10 ^ 48

/-- The Higgs mass needs tuning no worse than 1 part in 100, while the
cosmological constant still needs tuning of at least 1 part in 10^54. -/
def Result (w : World) : Prop :=
  topLoopShift w ≤ 100 * higgsMass ^ 2 ∧
  10 ^ 54 * observedVacuumEnergy ≤ vacuumShift w
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **MATCH.** The two numbered statements in the English match Result: a top-loop shift of at most 100 m_H², and a vacuum shift of at least 10^54 × 2.6e-47 GeV⁴. The extra claims do not.
  - **"Only the specific window gives both."** This is not in Result. Result is an implication that holds inside the window. Nothing proves that the window is necessary. The N=1 and N=10^100 counterexamples are argued in prose, not in Lean.
  - **"Fix the Higgs hierarchy problem."** This overstates a one-loop top-only estimate with y_t=1. Tuning of 1% is a little hierarchy, not a fix.
  - **"Leave the cosmological constant problem almost untouched."** This is false as framing. The cutoff falls from M_P (about 10^123 tuning) to about 1–4 TeV (about 10^54 tuning). That removes about 70 orders of magnitude, so most of the problem is touched. Result only says that at least 10^54 remains.
- **FROM_WILD.** Result does use the wild part. The N window plus the species bound pins Λ² to [1.49e5, 1.49e7] GeV², which is Λ ≈ 0.39–3.9 TeV, and both bounds are used. With N=1 the Higgs half fails, so the dependence is real. However, Result is only arithmetic on "Λ ≈ TeV". The species mechanism contributes nothing beyond fixing that number. Any TeV-cutoff hypothesis would give the same Result: large extra dimensions, RS, or a bare assumption that Λ = few TeV. The hypothesis is used in a real but generic way.
- **NOVELTY.** This is known.
  - The Higgs half is the stated motivation of Dvali–Redi (0710.4344) and Dvali (0706.2050): N ~ 10^32 brings the cutoff to about a TeV to solve the hierarchy problem.
  - The vacuum half is textbook. Any TeV cutoff gives ρ ~ TeV⁴, about 10^55–10^60 times the observed value (Weinberg 1989; Burgess, "The Cosmological Constant Problem"; Polchinski hep-th/0603249). The same point is made for ADD/RS scenarios.
  - Pairing them ("TeV gravity solves the hierarchy but not the CC") is standard commentary.
- **Verdict.** Do not keep it. It is a correct numerical instantiation of a TeV cutoff, but the English overclaims, and the content is textbook folklore.

Sources:
- [Dvali, arXiv:0706.2050](https://www.arxiv.org/abs/0706.2050)
- [Dvali & Redi, arXiv:0710.4344](https://arxiv.org/abs/0710.4344)
- [Gravitational inflaton decay and the hierarchy problem, arXiv:0711.3442](https://arxiv.org/pdf/0711.3442) (describes Dvali's N ~ 10^32, TeV-scale species)
- [Natural Philosophy versus Philosophy of Naturalness, arXiv:2001.10988](https://arxiv.org/pdf/2001.10988)
- [Why the Cosmological Constant Problem is Hard, hep-th/0006059](https://arxiv.org/pdf/hep-th/0006059)
- [Dvali, On S-Matrix Exclusion of de Sitter and Naturalness, arXiv:2105.08411](https://arxiv.org/pdf/2105.08411)
