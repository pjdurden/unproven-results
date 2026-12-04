# A two-dimensional UV makes the short-distance return probability vanish against the four-dimensional σ⁻² law

- Hypothesis: #16 Spacetime becomes two-dimensional at short distance ([file](../../hypotheses/016-spacetime-becomes-two-dimensional-at-short-distance.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [016-a-two-dimensional-uv-makes-the-short-distance-return-probabi-try1.lean](016-a-two-dimensional-uv-makes-the-short-distance-return-probabi-try1.lean)

## Result

Suppose a world's spectral dimension tends to 2 as σ → 0⁺. Then its diffusion return probability grows strictly more slowly than the four-dimensional law as σ → 0⁺:

  σ² · P(σ) → 0.

On a smooth 4-manifold the heat-kernel trace behaves like P(σ) ≈ V/(16π² σ²), so σ²P(σ) tends to a positive constant set by the spacetime volume (the leading Weyl coefficient). The result says this four-dimensional leading term vanishes at short distances. The proof also gives a quantitative bound: σ³P(σ)² stays bounded near 0, so P(σ) = O(σ^(-3/2)).

## How it follows from the hypothesis

1. **The dimension is below 3 near the Planck scale.** Because d_S(σ) → 2 < 3, there is a δ > 0 with d_S(σ) < 3 for every σ in (0, δ). This uses the metric description of the filter near 0.
2. **An auxiliary function and its derivative.** Let F(σ) = σ³ P(σ)². By the product rule and the World's derivative axiom, F′(σ) = 3σ²P² + 2σ³PP′ = σ²P · (3P + 2σP′).
3. **F′ is nonnegative on (0, δ).** d_S < 3 means −2σP′/P < 3. Multiplying by P > 0 gives 3P + 2σP′ > 0, so F′ ≥ 0.
4. **F is monotone.** By the monotonicity form of the mean value theorem, F is monotone on (0, δ). So for 0 < σ < δ/2 we get F(σ) ≤ K, where K = F(δ/2) is a fixed number.
5. **Squeeze.** (σ²P)² = σ · F(σ) ≤ σK. Together with (σ²P)² ≥ 0, the squeeze theorem gives (σ²P)² → 0 as σ → 0⁺.
6. **Take square roots.** σ²P > 0, so σ²P = √((σ²P)²). Since √ is continuous, σ²P → √0 = 0.

## Why the hypothesis is needed

The world `w2`, with P(σ) = σ⁻², satisfies every World axiom, including d_S → 4 at long distances. It is four-dimensional at every scale, and σ²P(σ) = 1 for all σ > 0, so the Result fails there. The argument depends on d_S being below 3 near σ = 0. That bound is what makes σ³P² monotone, and it comes only from the reduction to two dimensions.

```lean
/-- Short-distance suppression of the return probability relative to the
four-dimensional law `P σ ∝ σ⁻²`: `σ² P(σ) → 0` as `σ → 0⁺`. -/
def Result (w : World) : Prop :=
  Filter.Tendsto (fun σ : ℝ => σ ^ 2 * w.P σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The Lean `Result` says only σ²·P(σ) → 0 as σ → 0⁺. The English goes further. It claims a quantitative bound, "σ³P² stays bounded, so P = O(σ^(-3/2))", which is not part of `Result`. It also brings in Weyl and heat-kernel physics that the theorem does not formalize, and that physics is partly wrong for this model. On a smooth compact 4-manifold, the V/(16π²σ²) law is the *small*-σ behaviour, and d_S → 0 at large σ, not 4. So the "world" in the commentary does not even satisfy `ir_four`. Because the English claims more than the Lean, MATCH is NO.
- **FROM_WILD.** The proof uses only d_S < 3 on some interval (0, δ). Any UV limit d_S → d* < 4 gives the same conclusion (take a threshold between d* and 4), so two dimensions plays no role and `ir_four` is never used. The argument just integrates the definition. d_S = −2·d log P / d log σ, so d_S < 4 − ε means log(σ²P) is monotone with slope bounded away from 0, and σ²P → 0 follows. That is calculus applied to the hypothesis, not a consequence of the wild physics. In words, the result says "the spectral dimension below 4 at short distance means the return probability grows more slowly than σ⁻²", which is a weakened restatement of the definition of spectral dimension. The `w2` counterexample shows only that some dimension drop is needed, not that two is.
- **NOVELTY.** P(σ) ∼ σ^(−d_S/2) is the standard definition of spectral dimension. Carlip writes K(x,x;s) ∼ (4πs)^(−d_S/2), and with d_S = 2 that gives P ∼ σ⁻¹, so σ²P → 0 immediately. I ran one search, which confirmed the standard definition; it did not turn up this exact corollary written out anywhere, but it follows in one line from that definition. Sources: [Carlip 1605.05694](https://ar5iv.arxiv.org/html/1605.05694), [Carlip 1904.04379](https://ar5iv.arxiv.org/html/1904.04379), [arXiv:1708.07445](https://arxiv.org/pdf/1708.07445), [arXiv:1202.2710](https://ar5iv.labs.arxiv.org/html/1202.2710).
- **Verdict.** Not worth keeping. It is a trivial weakening of the hypothesis, and the English oversells it.
