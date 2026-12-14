# Return probability at short distances scales like 1/σ under any fixed change of diffusion time

- Hypothesis: #16 Spacetime becomes two-dimensional at short distance ([file](../../hypotheses/016-spacetime-becomes-two-dimensional-at-short-distance.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [016-return-probability-at-short-distances-scales-like-1-under-an-try2.lean](016-return-probability-at-short-distances-scales-like-1-under-an-try2.lean)

## Result
Fix any ratio λ > 0 between two diffusion times. If the hypothesis holds, then as σ → 0⁺

  P(λσ) / P(σ) → 1/λ.

In words: at short distances, multiplying the diffusion time by any factor divides the return probability by that same factor, as it would in exactly two dimensions. In four dimensions the factor would be 1/λ², and with a limiting dimension d it would be λ^(−d/2). So the exact value 2 is what gives the exponent −1.

This also covers the finite-difference estimator d(σ, λ) = −2 log(P(λσ)/P(σ)) / log λ, which is how lattice studies actually measure spectral dimension. For every step ratio λ ≠ 1 it tends to 2. The Result therefore says that a two-time measurement gives 2 for every step ratio, not only the derivative at a single point.

## How it follows from the hypothesis
1. Set g(σ) = log(σ·P(σ)) for σ > 0. Since P is positive and differentiable, g'(σ) = (2 − d_S(σ)) / (2σ) (`gLog_deriv`). The constant 2 in the numerator is the dimension under test.
2. Take ε > 0. Let m = min(1, λ) and M = max(1, λ). By the hypothesis, |d_S(t) − 2| < ε' for every 0 < t < δ₀, where ε' = εm/(|λ−1|+1).
3. Choose σ < δ₀/M. Then the whole interval [mσ, Mσ] lies inside (0, δ₀) and contains both σ and λσ. On that interval |g'(t)| ≤ ε'/(2mσ).
4. The mean value inequality on that convex interval gives |g(λσ) − g(σ)| ≤ ε'/(2mσ) · |λ−1|σ = ε·|λ−1|/(2(|λ−1|+1)) < ε. This bound does not depend on σ, so g(λσ) − g(σ) → 0 (`gLog_ratio`).
5. Exponentiating, λσP(λσ) / (σP(σ)) = exp(g(λσ) − g(σ)) → 1. Hence P(λσ)/P(σ) = λ⁻¹·exp(…) → 1/λ (`main`).

## Why the hypothesis is needed
`World` only fixes the long-distance behaviour (d_S → 4 as σ → ∞), so its short-distance behaviour is free. In the world w2, with P = σ⁻², the ratio is P(2σ)/P(σ) = 1/4 for every σ, not 1/2, so the Result fails (`needs`). The proof also shows that knowing only "the dimension drops below 4" is not enough. A world whose short-distance dimension tends to 3 gives the ratio λ^(−3/2), which also fails the Result. The Result needs the limit to be exactly 2.

```lean
/-- Short-distance scaling of the return probability: for every fixed ratio `lam > 0`
of diffusion times, `P (lam σ) / P σ → 1 / lam` as `σ → 0⁺` (the two-dimensional law). -/
def Result (w : World) : Prop :=
  ∀ lam : ℝ, 0 < lam →
    Filter.Tendsto (fun σ : ℝ => w.P (lam * σ) / w.P σ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds lam⁻¹)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English headline and the Result say the same thing: for every λ > 0, P(λσ)/P(σ) → 1/λ as σ → 0⁺. The extra statements are harmless. The finite-difference estimator claim, d(σ,λ) → 2 for λ ≠ 1, follows at once by taking a continuous log. The remarks that a limiting dimension of 4 or 3 gives λ⁻² or λ^(−3/2) are commentary and are not part of the Result.

- **The wild part does no work here.** The hypothesis says σP′/P → −1, which is exactly d_S → 2. The Result says P is regularly varying at 0⁺ with index −1. Getting from the first to the second is the textbook step from smooth variation to regular variation in Karamata theory: integrate the log-derivative from σ to λσ, and the error term vanishes because ∫dt/t over that interval is the fixed number log λ. The Lean proof (steps 1–5) is that argument written out with explicit constants. Nothing about the physics of dimension 2 enters; the same argument works for any limit d. So the Result is the hypothesis rewritten from derivative form to ratio form, plus standard analysis. It does not need the long-distance assumption (d_S → 4) at all. The "needs" counterexample, w2 with P = σ⁻², only shows that the hypothesis is not already built into `World`. That does not make the Result new.

- **No new physics.** In the quantum gravity literature the scaling P(σ) ~ σ^(−d_S/2) is the definition of spectral dimension. Lattice studies such as CDT already measure d_S with log-ratio and finite-difference estimators. "A two-time measurement gives 2 for every step ratio" is how those papers already read d_S → 2. Being a physics consequence would require a link to something independent of the definition, such as propagator UV behaviour or a count of graviton degrees of freedom; the Result has none.

- **Searches.**
  1. Spectral dimension, the return-probability scaling σ^(−d_S/2), and finite-difference estimators in CDT. Standard: Ambjørn–Jurkiewicz–Loll report d_S(σ → 0) = 1.95 ± 0.10 ([hep-th/0505113](https://arxiv.org/pdf/hep-th/0505113v1)); see also [Carlip 0909.3329](https://arxiv.org/pdf/0909.3329), [Carlip 1207.4503](https://arxiv.org/pdf/1207.4503) and [Coumbe–Jurkiewicz, JHEP03(2015)151](https://link.springer.com/content/pdf/10.1007/JHEP03(2015)151.pdf). Coumbe–Jurkiewicz report a short-distance value near 3/2 rather than 2, so the exact value is itself disputed.
  2. Smooth variation implies regular variation (Karamata). This is standard: [Encyclopedia of Math: Karamata theory](https://encyclopediaofmath.org/wiki/Karamata_theory), [MathWorld: Regular Variation](https://mathworld.wolfram.com/RegularVariation.html), [Wikipedia: Slowly varying function](https://en.wikipedia.com/wiki/Slowly_varying_function).

  Neither search turned up this exact Lean statement, but its content is a known and essentially definitional reformulation.

- **Verdict: not worth keeping.** It restates the hypothesis through a standard analysis lemma and adds no physical content.
