# Two-dimensional spectral dimension at short distances makes the return probability grow strictly slower than in flat 4D

- Hypothesis: #16 Spacetime becomes two-dimensional at short distance ([file](../../hypotheses/016-spacetime-becomes-two-dimensional-at-short-distance.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [016-two-dimensional-spectral-dimension-at-short-distances-makes-try1.lean](016-two-dimensional-spectral-dimension-at-short-distances-makes-try1.lean)

## Result
In any World where the hypothesis holds, the return probability grows more slowly than the flat four-dimensional law `P ∝ σ^(-2)` as the diffusion time goes to zero:

  σ² · P(σ) → 0 as σ → 0⁺.

So at Planck-scale diffusion times, a random walker returns to its starting point much less often than it would in classical four-dimensional spacetime with the same normalization. The only input is the limiting value of `d_S`. Nothing is assumed about how `P` itself behaves near zero.

## How it follows from the hypothesis
1. Since `d_S(σ) → 2 < 3`, there is a `δ > 0` with `d_S(σ) < 3` for every `σ ∈ (0, δ)`.
2. Take `f(σ) = σ³ P(σ)²`. Its derivative is `f'(σ) = σ² P(σ) (3P(σ) + 2σP'(σ))`. Because `P > 0`, the inequality `-2σP'/P < 3` is equivalent to `3P + 2σP' > 0`, so `f' ≥ 0` on `(0, δ)`. In fact `f' = σ²P²(3 - d_S)`, so the sign of `f'` comes from `d_S` lying below 3.
3. A nonnegative derivative on a convex set makes `f` monotone on `(0, δ)`. So for `σ < δ/2` we have `f(σ) ≤ C := f(δ/2)`.
4. Then `(σ² P(σ))² = σ · f(σ) ≤ C σ` on `(0, δ/2)`. Since this is squeezed between `0` and `Cσ`, `(σ²P)² → 0`.
5. Taking square roots, and using `σ²P ≥ 0`, gives `σ² P(σ) → 0`.

## Why the hypothesis is needed
The World `w2` with `P(σ) = 1/σ²` has `d_S ≡ 4` and satisfies every axiom of `World`. In it, `σ² P(σ) = 1` for all `σ > 0`, so the limit is `1`, not `0`. The long-distance condition `d_S → 4` says nothing about small `σ`. The suppression comes only from the effective dimension dropping below 4 at short distances, and the proof uses the margin `d_S < 3` that the limit value 2 provides.

```lean
/-- The return probability is suppressed relative to the flat four-dimensional law
`P ∝ σ^(-2)` at short distances: `σ² P(σ) → 0` as `σ → 0⁺`. -/
def Result (w : World) : Prop :=
  Filter.Tendsto (fun σ : ℝ => σ ^ 2 * w.P σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English and the Lean say the same thing: σ²·P(σ) → 0 as σ → 0⁺. The phrase "with the same normalization" is vague, but the limit statement does not depend on how P is normalized, so the English does not claim more than the Lean.
- **Not from the wild part.** The hypothesis is genuinely used. `w2` shows the result fails without it. But the result is a weaker form of the hypothesis, not a consequence of it. By definition, d_S = −2 d log P / d log σ. So d_S → 2 already means P(σ) = σ^(−1+o(1)) as σ → 0⁺, and σ²P = σ^(1+o(1)) → 0 follows at once. The proof (monotonicity of σ³P², then a squeeze) just integrates the definition of spectral dimension once. Any limiting d_S below 4 gives the same result, so the specific value 2 and the "one space, one time" content play no role. Nothing physical comes out that a reader of the hypothesis doesn't already have: "P grows slower than the 4D law" is simply what "d_S < 4 in the UV" means. This is a restatement or special case, so NO.
- **Already known.** P ∼ σ^(−d_S/2) for small σ is the standard definition and use of spectral dimension in this literature. Carlip writes K(x,x;s) ∼ (4πs)^(−d_S/2) for small s ([arXiv:0909.3329](https://arxiv.org/pdf/0909.3329)), and P(σ) ∝ σ^(−d/2) appears in [arXiv:1708.07445](https://arxiv.org/pdf/1708.07445). The operational definition d_s = −2 ∂ln P/∂ln s is in [arXiv:1507.00330](https://arxiv.org/pdf/1507.00330), and the same setup is in [arXiv:2301.06068](https://arxiv.org/pdf/2301.06068). The suppression relative to σ^(−2) follows immediately from these.
- **Verdict:** Not worth keeping. It is a correct calculus exercise, but it adds nothing beyond the hypothesis itself.

Search used: "spectral dimension return probability P(σ) ~ σ^{-d_s/2} short distance dimensional reduction heat kernel".
