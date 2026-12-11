# Two-dimensional short-distance spacetime makes the return probability scale exactly as 1/σ

- Hypothesis: #16 Spacetime becomes two-dimensional at short distance ([file](../../hypotheses/016-spacetime-becomes-two-dimensional-at-short-distance.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [016-two-dimensional-short-distance-spacetime-makes-the-return-pr-try3.lean](016-two-dimensional-short-distance-spacetime-makes-the-return-pr-try3.lean)

## Result
Take any world whose spectral dimension tends to 2 as σ → 0⁺. Fix any factor c > 0 and change the diffusion time from σ to cσ. In the limit σ → 0⁺, the return probability changes by exactly the factor 1/c:

  P(cσ) / P(σ) → 1/c  as σ → 0⁺.

For example, halving the diffusion time doubles the chance of return. In a four-dimensional world it would multiply it by four.

The hypothesis is about a log-derivative. It only says how fast log P changes at each single scale. The Result is about finite ratios of the return probability itself, between two scales a fixed factor apart. The hypothesis places no regularity condition on P′, and the conclusion still holds.

This also bears on the hypothesis's status line, which says that different definitions of dimension disagree. Simulations sample diffusion at discrete steps, so they use a two-point estimator, d_c(σ) = −2 log(P(cσ)/P(σ)) / log c. The Result shows that this estimator also tends to 2 for every step ratio c. Here the derivative definition and the discrete one cannot disagree.

## How it follows from the hypothesis
1. Switch to logarithmic diffusion time t = log σ and set F(t) = log P(eᵗ) + t. By the chain rule, F′(t) = P′(eᵗ)eᵗ/P(eᵗ) + 1 (`F_deriv`).
2. This derivative equals (2 − d_S(eᵗ))/2 (`F_deriv_eq`). So F is flat exactly where spacetime is two-dimensional.
3. Fix ε > 0 and choose η > 0 with η(|log c| + 1) = ε. By the hypothesis there is a δ > 0 such that |d_S(s) − 2| < η for all 0 < s < δ. So |F′(t)| ≤ η on the half-line t < log δ (`hbound`).
4. The mean value inequality on that convex half-line gives |F(t₂) − F(t₁)| ≤ η|t₂ − t₁|. This step does not need P′ to be continuous.
5. When σ is small enough, both σ and cσ are below δ. Take t₁ = log σ and t₂ = log(cσ) = log c + log σ. Then |log P(cσ) − log P(σ) + log c| ≤ η|log c| < ε. So log P(cσ) − log P(σ) → −log c (`log_ratio`).
6. Apply the continuous function exp and use exp(log P) = P, which holds because P > 0. This gives P(cσ)/P(σ) → exp(−log c) = 1/c (`main`).

## Why the hypothesis is needed
The four-dimensional world w2 has P(σ) = 1/σ². It satisfies every assumption in `World`, including d_S → 4 at long distances. In w2, P(2σ)/P(σ) = 1/4 at every scale, not 1/2, so the Result fails (`needs`). In general, a short-distance dimension d makes the ratio tend to c^(−d/2). So the 1/c law holds only when the short-distance value is exactly 2.

```lean
/-- Short-distance scaling law of the return probability: for every fixed factor
`c > 0`, rescaling the diffusion time by `c` multiplies the return probability
by `1/c` in the limit `σ → 0⁺` (two-dimensional heat-kernel scaling). -/
def Result (w : World) : Prop :=
  ∀ c : ℝ, 0 < c →
    Filter.Tendsto (fun σ : ℝ => w.P (c * σ) / w.P σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds c⁻¹)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails.** The English headline says the return probability scales "exactly as 1/σ". The Lean `Result` is weaker. It only says that P(cσ)/P(σ) → 1/c for each fixed c, which means P is regularly varying with index −1 at 0⁺. That allows P(σ) = L(σ)/σ for any slowly varying L. For example, P(σ) = log(1/σ)/σ, or P(σ) = σ⁻¹·exp(√log(1/σ)), has d_S → 2 but does not scale as 1/σ. The text also claims "the 1/c law holds only when the short-distance value is exactly 2". That converse is not proved: `needs` only shows one counterexample, the w2 world where d_S ≡ 4. A further claim is that the derivative and two-point estimators "cannot disagree". That is true only in the σ→0 limit, and the Result does not show it at any finite σ, which is the regime simulations actually use. So the English says more than the Lean states.
- **FROM_WILD fails.** The Result is a textbook fact of real analysis applied directly to the hypothesis. Writing ρ = −d_S/2, the condition σP′/P → ρ implies P(cσ)/P(σ) → c^ρ. This is the "smooth variation implies regular variation" direction of Karamata theory, and its proof is the one-line integration of (log P)′ over [σ, cσ]. The modelling assumptions in `World` play no part: `ir_four` is never used. The Result is just d_S → 2 restated as a finite-ratio scaling law, which is a special case and reformulation of the hypothesis. It adds no new physics. It also does not depend on whether "2" is physically wild, because the same argument gives c^(−d/2) for any limit d. Physicists already treat P ~ σ^(−d_S/2) at short scales as the meaning of spectral dimension (Carlip).
- **NOVELTY: known.** The mathematical step is standard regular-variation theory: Karamata representation, and the smooth-variation corollary (e.g. Cor. 2.4.5 of arXiv:2407.17820). The physics reading, that return probability goes as σ^(−d_S/2) and so like 1/σ when d_S = 2, is standard in the dimensional-reduction literature. Finite-difference or two-point estimators of d_S are also routine in CDT and other numerical work.
- **Verdict: not worth keeping.** It is a correct but trivial reformulation of the hypothesis, and its English summary overclaims.

Searches:
1. Regular variation and the Karamata representation: [arXiv:2407.17820](https://arxiv.org/pdf/2407.17820), [Wikipedia: Slowly varying function](https://en.wikipedia.com/wiki/Slowly_varying_function), [arXiv:1307.5305](https://ar5iv.arxiv.org/html/1307.5305), [arXiv:2504.11655](https://arxiv.org/html/2504.11655v1)
2. Spectral dimension and heat-kernel return probability: [Carlip arXiv:0909.3329](https://ar5iv.labs.arxiv.org/html/0909.3329), [Carlip arXiv:1904.04379](https://ar5iv.arxiv.org/html/1904.04379), [Carlip arXiv:1605.05694](https://ar5iv.labs.arxiv.org/html/1605.05694), [arXiv:1009.1136](https://pdf.arxiv.org/pdf/1009.1136)
