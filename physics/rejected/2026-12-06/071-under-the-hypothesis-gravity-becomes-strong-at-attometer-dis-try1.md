# Under the hypothesis, gravity becomes strong at attometer distances

- Hypothesis: #71 10^32 particle species weaken gravity ([file](../../hypotheses/071-10-32-particle-species-weaken-gravity.md), [Lean](../../formal/H071.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [071-under-the-hypothesis-gravity-becomes-strong-at-attometer-dis-try1.lean](071-under-the-hypothesis-gravity-becomes-strong-at-attometer-dis-try1.lean)

## Result
Using ħc ≈ 1.973 × 10⁻¹⁶ GeV·m, the distance at which gravity becomes strong is ℓ = ħc / (black-hole threshold). If the hypothesis holds, this distance lies strictly between 10⁻²⁰ m and 10⁻¹⁸ m. That is only about 1000 times smaller than a proton, and about 10¹⁶ times larger than the Planck length (about 1.6 × 10⁻³⁵ m). Gravity would stop being a feeble long-distance force at scales close to the reach of subnuclear physics.

## How it follows from the hypothesis
1. The species bound with M_P = 1.22 × 10¹⁹ GeV gives Λ²·N = (1.22 × 10¹⁹)².
2. From N ≥ 10³¹ we get Λ²·10³¹ ≤ Λ²·N = M_P², so Λ² ≤ 1.4884 × 10⁷. If Λ ≥ 19730 then Λ² ≥ 3.89 × 10⁸, which is a contradiction. So Λ < 19730 GeV.
3. From N ≤ 10³³ we get M_P² = Λ²·N ≤ Λ²·10³³, so Λ² ≥ 1.4884 × 10⁵. If Λ ≤ 197.3 then Λ² ≤ 3.9 × 10⁴, which is a contradiction. So Λ > 197.3 GeV.
4. The black-hole threshold equals Λ. Dividing ħc by a number in (197.3, 19730) GeV gives a length in (10⁻²⁰, 10⁻¹⁸) m.

## Why the hypothesis is needed
With a single species (N = 1), the cutoff is the ordinary Planck mass of 1.22 × 10¹⁹ GeV. The strong-gravity length is then about 1.6 × 10⁻³⁵ m, far below 10⁻²⁰ m, so the Result fails. Only the huge species count pulls the scale out to attometers.

```lean
/-- ħc in GeV·metre (≈ 1.973e-16). -/
def hbarC : ℝ := 1973 / 10 ^ 19

/-- The length at which gravity becomes strong (ħc divided by the black-hole
threshold) lies strictly between 1e-20 m and 1e-18 m. -/
def Result (w : World) : Prop :=
  1 / (10 : ℝ) ^ 20 < hbarC / w.bhThreshold ∧ hbarC / w.bhThreshold < 1 / (10 : ℝ) ^ 18
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The headline matches the Lean Result: ħc divided by the black-hole threshold lies strictly between 1e-20 m and 1e-18 m. But the English adds claims the Result does not contain. It calls the length "only about 1000 times smaller than a proton", while the proton radius is about 0.84e-15 m, so the range is really about 10³ to 10⁵ times smaller. It also says the length is "about 10¹⁶ times larger than the Planck length", which the Result never mentions. "Attometer distances" is also loose, because most of the range lies below 1 am. These claims go beyond what Lean checked, so the English says more than the Result.
- **FROM_WILD:** The Result is a restatement of the hypothesis's own consequence. The hypothesis says N ≈ 1e32, so Λ ≈ TeV. The Result just turns Λ into a length using ħc. The only physics in it is the modelling axiom Λ²N = M_P² together with bhThreshold = cutoff; the rest is unit conversion. The N = 1 counterexample only shows that the hypothesis is needed to set the number. Nothing new follows from the wild part.
- **NOVELTY:** The species length L_N = √N · l_P, the shortest distance at which gravity becomes strong, is standard in Dvali's species-bound papers. Plugging in N = 10³² gives L ≈ 10¹⁶ × 1.6e-35 m ≈ 1.6e-19 m, which is the same as the TeV cutoff Dvali–Redi already state. Search: "Dvali species bound 10^32 species gravity strong at distance". It confirmed the M_P/√N bound, the length 1/M_N as the cutoff where gravity gets strong, and the 10³² species at the weak scale. It did not return the exact cm figure, but that figure is a direct calculation from the bound.
- **Verdict:** Not worth keeping. It is a unit conversion of the stated hypothesis, and the English oversells it.
- Sources: [0710.4344](https://web3.arxiv.org/abs/0710.4344), [0907.3237](https://ar5iv.arxiv.org/html/0907.3237), [1004.3744](https://arxiv.org/pdf/1004.3744), [2303.13580](https://arxiv.org/pdf/2303.13580)
