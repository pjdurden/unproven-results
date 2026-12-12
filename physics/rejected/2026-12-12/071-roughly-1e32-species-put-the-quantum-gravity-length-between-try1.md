# Roughly 1e32 species put the quantum-gravity length between 1e-20 m and 1e-18 m

- Hypothesis: #71 10^32 particle species weaken gravity ([file](../../hypotheses/071-10-32-particle-species-weaken-gravity.md), [Lean](../../formal/H071.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [071-roughly-1e32-species-put-the-quantum-gravity-length-between-try1.lean](071-roughly-1e32-species-put-the-quantum-gravity-length-between-try1.lean)

## Result
Convert the cutoff to a length with ħc ≈ 1.973e-16 GeV·m, so that L = ħc / Λ. Gravity becomes strong at this length. With N between 1e31 and 1e33, L is strictly between 1e-20 m and 1e-18 m (attometer scale). In standard general relativity (N = 1), the same length is about 1.6e-35 m. The hypothesis therefore moves strong gravity about fifteen orders of magnitude closer to distances that experiments can resolve.

## How it follows from the hypothesis
1. The species bound with M_P = 1.22e19 GeV gives Λ² N = (1.22e19)².
2. Lower bound on Λ. Suppose Λ ≤ 197.3 GeV. Then Λ² ≤ 197.3², and since N ≤ 1e33, Λ² N ≤ 197.3² · 1e33 ≈ 3.9e37. That is less than (1.22e19)² ≈ 1.49e38, which is a contradiction. So Λ > 197.3 GeV.
3. Upper bound on Λ. Suppose Λ ≥ 19730 GeV. Then Λ² N ≥ 19730² · 1e31 ≈ 3.9e39, which is greater than 1.49e38. That is also a contradiction. So Λ < 19730 GeV.
4. L = ħc/Λ, and ħc · 1e18 = 197.3 while ħc · 1e20 = 19730. So step 2 gives L < 1e-18 m and step 3 gives L > 1e-20 m.

## Why the hypothesis is needed
With N = 1 (ordinary gravity, no hidden species), Λ = M_P and L ≈ 1.6e-35 m, which is far outside the window. The attometer window comes from the lower and upper bounds on N in the hypothesis. Nothing else in the model fixes it.

```lean
/-- ħc in GeV·m (≈ 1.973e-16). -/
def hbarC : ℝ := 1973 / 10 ^ 19

/-- The length scale (in meters) at which gravity becomes strong: ħc / Λ. -/
def qgLength (w : World) : ℝ := hbarC / w.cutoff

/-- Gravity becomes strong at attometer distances: between 1e-20 m and 1e-18 m. -/
def Result (w : World) : Prop :=
  1 / (10 : ℝ) ^ 20 < qgLength w ∧ qgLength w < 1 / (10 : ℝ) ^ 18
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** `Result` says 1e-20 m < ħc/Λ < 1e-18 m, and the English claim says the same thing. The extra prose about N = 1 giving about 1.6e-35 m is commentary, not part of the claim. A sanity check on the window: N = 1e31 gives Λ ≈ 3.9 TeV and L ≈ 5e-20 m; N = 1e32 gives Λ ≈ 1.2 TeV and L ≈ 1.6e-19 m; N = 1e33 gives Λ ≈ 386 GeV and L ≈ 5e-19 m. All three land inside the window, so the claim is consistent.
- **FROM_WILD:** The hypothesis is used in a real way, since N = 1 falls outside the window. But the Result is only a restatement. Combining the species bound, which is a modelling assumption, with N ∈ [1e31, 1e33] gives Λ = M_P/√N ≈ 0.4–4 TeV. The English hypothesis already says this ("true scale of quantum gravity is near 1 TeV"). The Result then just divides by ħc to turn that energy into a length. It is the hypothesis's own consequence restated in different units, with nothing new derived. Answer: NO.
- **NOVELTY:** Dvali and Redi already treat Λ_G ≈ M_P/√N as the scale where gravity becomes strong. They describe black holes of size Λ_G⁻¹ and note that N ~ 1e32 lowers the cutoff to about a TeV. Converting a TeV to roughly 1e-19 m (about 1e-17 cm) is textbook. A web search did not turn up the exact "10^-17 cm" wording, but the content is in these papers.
  - [arXiv:0710.4344, Dvali & Redi, *Black Hole Bound on the Number of Species*](https://ar5iv.labs.arxiv.org/html/0710.4344)
  - [arXiv:0706.2050, Dvali, *Black Holes and Large N Species Solution to the Hierarchy Problem*](https://alphaxiv.org/abs/0706.2050)
  - [arXiv:0806.3801, Dvali, *Nature of Microscopic Black Holes and Gravity in Theories with Particle Species*](https://ar5iv.labs.arxiv.org/html/0806.3801)
  - [arXiv:0905.1709, Dvali & Redi](https://ar5iv.arxiv.org/html/0905.1709)
  - [arXiv:0804.0769, *Gravity Cutoff in Theories*](https://ar5iv.labs.arxiv.org/html/0804.0769)
- **Verdict:** Not worth keeping. It is a correct unit conversion of the hypothesis's stated TeV cutoff, already in the literature.
