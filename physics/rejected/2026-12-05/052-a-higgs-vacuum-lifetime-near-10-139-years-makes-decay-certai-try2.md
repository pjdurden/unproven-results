# A Higgs vacuum lifetime near 10^139 years makes decay certain but negligible for 10^100 years

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [052-a-higgs-vacuum-lifetime-near-10-139-years-makes-decay-certai-try2.lean](052-a-higgs-vacuum-lifetime-near-10-139-years-makes-decay-certai-try2.lean)

## Result
Let S(t) = exp(-Γ t⁴) be the probability that no true-vacuum bubble has nucleated in a past light-cone four-volume t⁴. This is the Poisson survival probability. It uses the same four-volume as the lifetime definition Γ τ⁴ = 1. If the hypothesis holds, then:

1. **Decay is certain:** S(t) → 0 as t → ∞.
2. **Safe for a very long time:** S(10^100 yr) ≥ 1 − 10^(−152). Over a googol years, the chance that a bubble has formed is at most 10^(−152).
3. **The median lifetime is pinned down:** S(10^137 yr) > 1/2 and S(10^141 yr) < 1/2. So the survival probability drops below one half somewhere between 10^137 and 10^141 years.

## How it follows from the hypothesis
1. Take the witness τ from the hypothesis, with Γ τ⁴ = 1. For any t, Γ t⁴ = (t/τ)⁴ (lemma `key`).
2. Using τ ≥ 10^138: 10^100/τ ≤ 10^(−38), so Γ (10^100)⁴ ≤ 10^(−152) (`boundA`). Also 10^137/τ ≤ 1/10, so Γ (10^137)⁴ ≤ 10^(−4) (`boundB`).
3. Using τ ≤ 10^140: 10^141/τ ≥ 10, so Γ (10^141)⁴ ≥ 10^4 (`boundC`).
4. From exp(x) ≥ 1 + x at x = −y we get exp(−y) ≥ 1 − y. With steps 2 and 3 this gives S(10^100) ≥ 1 − 10^(−152) and S(10^137) ≥ 1 − 10^(−4) > 1/2 (`surv_ge`, `surv_half`).
5. Since exp(y) ≥ 1 + y ≥ 10001 and exp(−y)·exp(y) = 1, we get S(10^141) ≤ 1/10001 < 1/2 (`surv_small`).
6. t⁴ → ∞ (`quartic_tendsto`). Since Γ > 0 (the wild decay claim), Γ t⁴ → ∞, so exp(−Γ t⁴) → 0.

## Why the hypothesis is needed
Take a World whose vacuum is only metastable but where Γ = 0 (the toy potential with no tunnelling). There S(t) = 1 for every t, so the "decay is certain" part fails (`needs`). That part depends entirely on the claim that the vacuum actually tunnels. The numerical bounds in parts 2 and 3 depend on the claimed lifetime window of 10^138 to 10^140 years. With Γ = 1, for example, S(10^100) would be essentially zero.

```lean
/-- Probability that no true-vacuum bubble has nucleated in a past light-cone
four-volume `t ^ 4` (Poisson statistics with rate `Γ`). -/
def survival (w : World) (t : ℝ) : ℝ := Real.exp (-(w.Γ * t ^ 4))

/-- Decay is certain, yet the vacuum survives a googol years except with probability
at most `10^(-152)`, and the median survival time lies between `10^137` and `10^141` years. -/
def Result (w : World) : Prop :=
  Filter.Tendsto (survival w) Filter.atTop (nhds 0) ∧
  1 - 1 / (10 : ℝ) ^ 152 ≤ survival w ((10 : ℝ) ^ 100) ∧
  1 / 2 < survival w ((10 : ℝ) ^ 137) ∧
  survival w ((10 : ℝ) ^ 141) < 1 / 2
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English matches Result's four clauses: S(t) → 0, S(10^100) ≥ 1 − 10^(−152), S(10^137) > 1/2 and S(10^141) < 1/2. It claims nothing beyond them. Calling these "decay certain" and "median between 10^137 and 10^141 years" describes the formal statements correctly.
- **From the wild part:** No. Result is just the hypothesis's own lifetime claim, Γτ⁴ = 1 with τ ∈ [10^138, 10^140], fed through a survival function the authors defined themselves, exp(−Γt⁴). Every clause is arithmetic on (t/τ)⁴ plus exp(−y) ≥ 1 − y:
  - 10^(−152) is just (10^100/10^138)⁴.
  - The median window is just the hypothesis's τ window widened by one decade on each side.
  - "Decay certain" is just Γ > 0 restated, since exp(−Γt⁴) → 0 whenever Γ > 0.
  - The physical content is never used: the existence of a lower vacuum, the bubble wall reaching light speed, and V itself play no part.
  - Γ, τ and the survival function are free parameters fixed by the hypothesis, so the "Why the hypothesis is needed" counterexample (Γ = 0 gives S ≡ 1) only shows that the hypothesis is being restated. It does not show any physics is being used.
  - This is a unit conversion of the claimed lifetime into a probability. It adds no physics and is not worth keeping.
- **Novelty:** Known. Andreassen–Frost–Schwartz work out the lifetime from Γ and the past-light-cone four-volume, with decay probability exp(−ΓV). That is standard Coleman tunnelling. Their abstract gives a lifetime of about 10^139 years and a 95% CL lower bound of more than 10^58 years. That decay is negligible on timescales far shorter than τ follows directly from that work. One web search confirmed the paper and its numbers; none of the results discussed the light-cone volume definition.
- Sources: [arXiv:1707.08124](https://arxiv.org/abs/1707.08124v2), [ar5iv version](https://ar5iv.arxiv.org/html/1707.08124), [Harvard HETG news: The Complete Lifetime of the Standard Model](https://hetg.physics.harvard.edu/news/complete-lifetime-standard-model)
