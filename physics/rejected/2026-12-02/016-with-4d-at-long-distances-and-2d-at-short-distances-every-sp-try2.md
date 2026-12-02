# With 4D at long distances and 2D at short distances, every spectral dimension between 2 and 4 is reached at a scale where a rescaled return probability peaks

- Hypothesis: #16 Spacetime becomes two-dimensional at short distance ([file](../../hypotheses/016-spacetime-becomes-two-dimensional-at-short-distance.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [016-with-4d-at-long-distances-and-2d-at-short-distances-every-sp-try2.lean](016-with-4d-at-long-distances-and-2d-at-short-distances-every-sp-try2.lean)

## Result
Take a world whose spectral dimension is 4 at long distances, as every `World` is. Suppose its spectral dimension also goes to 2 at short distances. Then for **every** d with 2 < d < 4 there is a diffusion scale σ* > 0 where the spectral dimension equals d exactly. At that same scale, the rescaled return probability σ^(d/2)·P(σ) reaches its maximum over all scales σ > 0.

The model does not assume that d_S(σ) is continuous. P' is a derivative, but it need not be a continuous one. So the intermediate value theorem cannot be applied directly, and in principle the dimensional flow could skip over d = 3. The result shows that this cannot happen. Spacetime is effectively three-dimensional at some definite scale, and that scale is the peak of σ^(3/2)P(σ). This quantity works like an order parameter for the crossover.

## How it follows from the hypothesis
1. Fix d in (2, 4) and let f(σ) = σ^(d/2) P(σ). For σ > 0 its derivative is f'(σ) = (σ^(d/2)/σ)·(P(σ)/2)·(d − d_S(σ)). So f' has the same sign as d − d_S (`rescaled_hasDeriv`).
2. Apply the hypothesis. Because d_S → 2 < d as σ → 0⁺, there is an a > 0 with d_S < d on (0, a). So f is increasing on that interval (`mono_of`).
3. Apply the long-distance assumption. Because d_S → 4 > d as σ → ∞, there is a b₀ ≥ a/2 with d_S > d for all σ > b₀. So f is decreasing on (b₀, ∞) (`anti_of`).
4. f is continuous on the compact interval [a/2, b₀+1], so it attains a maximum there at some point c. Steps 2 and 3 give f(τ) ≤ f(a/2) ≤ f(c) for τ < a/2, and f(τ) ≤ f(b₀+1) ≤ f(c) for τ > b₀+1. So c is a global maximum of f on (0, ∞).
5. Since c > 0, c is a local maximum of f on ℝ, and Fermat's theorem gives f'(c) = 0. The prefactor (σ^(d/2)/σ)·(P/2) is positive, so d_S(c) = d.

## Why the hypothesis is needed
The world w2 with P = σ⁻² satisfies every `World` axiom and has d_S ≡ 4 everywhere. It never reaches d = 3, so `Result` fails for it (`needs`).

The proof depends on the exact short-distance value. To reach every d close to 2, the dimension has to drop below each such d near σ = 0. A short-distance limit of 2.5, for example, would not produce d = 2.2.

This is not the generic divergence of the heat kernel. In classical 4D spacetime the dimension never changes. No intermediate dimension appears, and no rescaled return probability has an interior peak.

```lean
/-- The rescaled return probability `σ^(d/2) · P(σ)`. It is constant on flat
`d`-dimensional space; it rises where the effective dimension is below `d`
and falls where it is above `d`. -/
def rescaled (w : World) (d σ : ℝ) : ℝ := σ ^ (d / 2) * w.P σ

/-- Every effective dimension strictly between 2 and 4 is realized at some
diffusion scale, and at that scale the rescaled return probability
`σ^(d/2) P(σ)` attains its global maximum over all scales. -/
def Result (w : World) : Prop :=
  ∀ d : ℝ, 2 < d → d < 4 → ∃ σ : ℝ, 0 < σ ∧ specDim w σ = d ∧
    ∀ τ : ℝ, 0 < τ → rescaled w d τ ≤ rescaled w d σ
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH:** The English matches `Result`: for every d in (2,4) there is a σ>0 where d_S(σ)=d exactly, and σ^(d/2)P(σ) reaches its global maximum over σ>0 there. Calling it an "order parameter" and saying "spacetime is effectively 3D at a definite scale" is just commentary, not an extra formal claim. One small overstatement: the English stresses that d_S need not be continuous, which makes the result sound deeper than it is. Since d_S = −2 d log P / d log σ is a log-derivative, it already has the intermediate-value property by Darboux's theorem. The "rescaled peak" is simply the Darboux/Rolle proof written out. This does not change the formal match.
- **FROM_WILD:** No. The conclusion is pure calculus about any positive differentiable P whose log-derivative tends to 2 at one end and 4 at the other. It is Darboux's intermediate-value property for derivatives, plus the fact that the critical points of σ^(d/2)P are exactly where d_S = d. The hypothesis is only used as a boundary value. The argument works the same for any two endpoint values L₁ < L₂, so it says nothing about quantum gravity, the Planck scale, or the value 2. Put simply, the physics claim "the dimension flows from 2 to 4" turns into the near-restatement "so it passes through every value in between". The `needs` counterexample (w2, with d_S ≡ 4) only shows that some limit other than 4 at small σ is required. It does not show anything that depends on the wild content. The "global max" part is also cheap: f rises then falls because of the sign of the endpoint limits. As a referee I would not keep this.
- **NOVELTY:** I searched for a spectral-dimension flow with an intermediate-value crossover and a maximum of σ^(d/2)P(σ). The results only cover the standard definitions and models where the dimension interpolates monotonically or smoothly from 2 to 4. None states this exact "rescaled peak" lemma. It is unpublished in the trivial sense: anyone in the field would regard it as obvious, so nobody writes it down.

Sources:
- [Diffusion in quantum geometry (1204.2550)](https://ar5iv.arxiv.org/html/1204.2550)
- [Quantum spectral dimension in QFT (1408.0199)](https://arxiv.org/pdf/1408.0199)
- [Quantum Einstein Gravity (1202.2274)](https://arxiv.org/pdf/1202.2274)
- [Black Hole Remnants from Dynamical Dimensional Reduction? (2111.05018)](https://arxiv.org/pdf/2111.05018)
