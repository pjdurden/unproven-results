# With 10^32 species, gravity becomes strong at distances between 10^-20 m and 10^-18 m

- Hypothesis: #71 10^32 particle species weaken gravity ([file](../../hypotheses/071-10-32-particle-species-weaken-gravity.md), [Lean](../../formal/H071.lean))
- Date: 2026-11-26
- Status: REJECTED
- Lean: [071-with-10-32-species-gravity-becomes-strong-at-distances-betwe-try1.lean](071-with-10-32-species-gravity-becomes-strong-at-distances-betwe-try1.lean)

## Result
Convert the quantum-gravity cutoff into a distance using ħc = 1.973 × 10^-16 GeV·m. The result is ℓ = ħc / Λ. Under the hypothesis, ℓ lies strictly between 10^-20 m and 10^-18 m.

So quantum gravity would become strong at about one ten-thousandth of a proton radius. That is 15 to 16 orders of magnitude longer than the Planck length of about 1.6 × 10^-35 m. Short-distance scattering experiments probe distances in this range.

## How it follows from the hypothesis
1. Substitute the Planck mass into the species bound. This gives Λ² N = (1.22 × 10^19)² = 1.4884 × 10^38.
2. Upper bound on Λ. Suppose Λ ≥ 19730. Then Λ² ≥ 19730², and the hypothesis gives N ≥ 10^31. So Λ² N ≥ 19730² × 10^31 ≈ 3.9 × 10^39, which is more than 1.4884 × 10^38. This contradicts step 1, so Λ < 19730 GeV.
3. Lower bound on Λ. Suppose Λ ≤ 197.3. Then Λ² ≤ 197.3², and the hypothesis gives N ≤ 10^33. So Λ² N ≤ 3.9 × 10^37, which is less than 1.4884 × 10^38. This also contradicts step 1, so Λ > 197.3 GeV.
4. Convert to a distance. Since Λ > 0, the inequality 10^-20 < ħc/Λ is the same as Λ < ħc × 10^20 = 19730. Likewise, ħc/Λ < 10^-18 is the same as Λ > ħc × 10^18 = 197.3. Steps 2 and 3 give both inequalities.

## Why the hypothesis is needed
Take a world with a single species (N = 1). The species bound then forces Λ = M_P = 1.22 × 10^19 GeV. That gives ℓ ≈ 1.6 × 10^-35 m, which is far below 10^-20 m, so the Result fails. The bound gives a distance in this range only when N is enormous, near 10^32.

```lean
/-- ħ c in GeV · metre (1.973e-16). -/
def hbarC : ℝ := 1973 / 10 ^ 19

/-- The length scale, in metres, at which gravity becomes strong. -/
def gravityLength (w : World) : ℝ := hbarC / w.cutoff

def Result (w : World) : Prop :=
  1 / (10 : ℝ) ^ 20 < gravityLength w ∧ gravityLength w < 1 / (10 : ℝ) ^ 18
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The headline claim matches Result. Under the hypothesis, N is between 10^31 and 10^33. That gives Λ = 1.22×10^19/√N, which runs from about 386 to 3,860 GeV. So ℓ = ħc/Λ runs from about 5×10^-20 to 5×10^-19 m, which is inside the stated range of 10^-20 to 10^-18 m. The English adds some commentary that the Lean statement does not contain: "one ten-thousandth of a proton radius", "15–16 orders above the Planck length" (the range actually covers about 15–17 orders), and "scattering experiments probe this range." These remarks are loosely right and don't change the claim, so I accept the match. Strictly, "With 10^32 species" should read "with 10^31 to 10^33 species."
- **FROM_WILD:** The proof does depend on the hypothesis. But the Result only restates it in other units. The hypothesis plus the species bound already says Λ is about 1 TeV. Dividing ħc by Λ turns 1 TeV into about 2×10^-19 m, which is just "1 TeV⁻¹ in metres." Nothing new comes from the wild part. The interval is wide enough that it only re-encodes the bounds on N. This is a restatement, so the answer is NO.
- **NOVELTY:** The species scale M_P/√N, and N about 10^32 putting it at the weak/TeV scale, are the central claims of Dvali–Redi (arXiv:0706.2050) and Dvali (arXiv:0710.4344). Dvali–Gómez–Lüst say directly that the species scale is a fundamental length: the size of the lightest quantum black holes. The 10^-19 m figure is the standard conversion of TeV⁻¹. The search did not find a paper quoting that exact number. This is still textbook material.
- **Verdict:** Not worth keeping. It is a unit-converted restatement of the hypothesis.

Sources:
- [Dvali, arXiv:0710.4344](https://web3.arxiv.org/abs/0710.4344)
- [Gravity Cutoff in Theories with Large Numbers of Species, arXiv:0804.0769](https://ar5iv.labs.arxiv.org/html/0804.0769)
- [Dvali–Gómez–Lüst, arXiv:1206.2365](https://ar5iv.arxiv.org/html/1206.2365)
- [arXiv:0806.3801](https://arxiv.org/pdf/0806.3801)
- [arXiv:1003.2850](https://web3.arxiv.org/pdf/1003.2850)
- [arXiv:0812.1940](https://web3.arxiv.org/pdf/0812.1940)
- [arXiv:0907.3237](https://ar5iv.arxiv.org/html/0907.3237)
- [arXiv:2103.15668](https://pdf.arxiv.org/pdf/2103.15668)
