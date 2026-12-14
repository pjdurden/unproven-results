# Short-distance return probability grows more slowly than in four dimensions

- Hypothesis: #16 Spacetime becomes two-dimensional at short distance ([file](../../hypotheses/016-spacetime-becomes-two-dimensional-at-short-distance.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [016-short-distance-return-probability-grows-more-slowly-than-in-try1.lean](016-short-distance-return-probability-grows-more-slowly-than-in-try1.lean)

## Result
Suppose the spectral dimension falls to 2 at short distances. Then, as the diffusion time goes to zero, the return probability grows more slowly than the four-dimensional law:

  σ² · P(σ) → 0 as σ → 0⁺.

On a smooth four-dimensional spacetime, P(σ) ∝ σ⁻², so σ²P tends to a nonzero constant. That constant is the leading heat-kernel coefficient, the Weyl volume term. It sets the strongest short-distance divergences of one-loop quantum field theory. Under the hypothesis this four-dimensional coefficient goes to zero, so the coincident-point heat kernel is strictly less singular than in four dimensions.

## How it follows from the hypothesis
1. Since d_S(σ) → 2 < 3, there is a δ > 0 with d_S(σ) < 3 for all σ in (0, δ).
2. Let g(σ) = σ³ P(σ)². Its derivative is g'(σ) = σ² P (3P + 2σP'). Because d_S = -2σP'/P < 3 and P > 0, we get -2σP' < 3P. So the bracket is positive and g' ≥ 0 on (0, δ).
3. By the monotonicity form of the mean value theorem, g is monotone on (0, δ). So for 0 < σ < δ/2, g(σ) ≤ M := g(δ/2).
4. Then (σ²P)² = σ · g(σ) ≤ σM, and σM → 0. By the squeeze theorem, (σ²P)² → 0.
5. Since σ²P > 0, taking square roots gives σ²P → 0.

## Why the hypothesis is needed
Take the world with P = σ⁻². Its spectral dimension is 4 at every scale and σ²P ≡ 1, so the Result fails there. The argument needs the short-distance dimension to be strictly below 4. The hypothesis supplies exactly that near σ = 0, while the long-distance assumption in `World` says nothing about it.

```lean
/-- The short-distance return probability grows strictly more slowly than the
four-dimensional law `P ∝ σ⁻²`: the four-dimensional (Weyl) coefficient vanishes. -/
def Result (w : World) : Prop :=
  Filter.Tendsto (fun σ : ℝ => σ ^ 2 * w.P σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Match.** The Lean `Result` says σ²·P(σ) → 0 as σ → 0⁺, and the English says the same thing. The extra wording ("Weyl coefficient vanishes", "less singular than 4D") is interpretation only. It adds no further claim, though it overstates the physics: in the frameworks it cites, the heat-kernel trace is not literally the Weyl term of a smooth 4D manifold.

**From the wild part.** No. The Result is a much weaker version of the Hypothesis, not a consequence of the wild physics. Since d_S = −2 d log P / d log σ, the limit d_S → 2 already means P = σ^(−1+o(1)). Any limit d_S → c < 4 gives P = o(σ⁻²), so the value 2, the part that makes the claim wild, is never used. The proof only needs "the short-distance dimension is strictly below 4", and it even weakens that to "below 3". What remains is a standard real-analysis fact: integrating a bound on a log-derivative gives a power-law bound. The counterexample world P = σ⁻² only shows that `World`'s infrared (long-distance) assumption doesn't settle the ultraviolet (short-distance) behaviour. It doesn't show the Result depends on anything specific to dimensional reduction. The heat-kernel and one-loop reading is just the definition of d_S < 4 put another way. As a lemma it's fine, but it isn't worth keeping as a result.

**Novelty.** The scaling P(σ) ∝ σ^(−d_S/2) is the defining relation for spectral dimension in this literature. The UV behaviour of the heat-kernel trace (∼1/σ when d_s = 2) is stated outright in the nonlocal-Green-function papers and the CDT papers. One search ("spectral dimension return probability σ^{-d_s/2} short distance heat kernel"), which immediately turned up the standard definition and the 1/σ form:
- [Carlip, Spontaneous Dimensional Reduction, arXiv:0909.3329](https://arxiv.org/pdf/0909.3329)
- [Spectral Dimension from Nonlocal Dynamics on Causal Sets, arXiv:1507.00330](https://arxiv.org/pdf/1507.00330)
- [Quantum spectral dimension in QFT, arXiv:1408.0199](https://ar5iv.arxiv.org/html/1408.0199)
- [Towards the map of quantum gravity, arXiv:1708.07445](https://arxiv.org/pdf/1708.07445)
- [Semiclassical and Continuum Limits of 4D CDT, arXiv:2301.06068](https://arxiv.org/pdf/2301.06068)
- [Ultraviolet dimensional reduction with zero-point length, arXiv:2112.01429](https://arxiv.org/pdf/2112.01429)

**Verdict: discard.**
