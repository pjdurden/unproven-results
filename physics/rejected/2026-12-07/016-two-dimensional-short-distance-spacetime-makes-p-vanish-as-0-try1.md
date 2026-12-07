# Two-dimensional short-distance spacetime makes σ²·P(σ) vanish as σ → 0⁺

- Hypothesis: #16 Spacetime becomes two-dimensional at short distance ([file](../../hypotheses/016-spacetime-becomes-two-dimensional-at-short-distance.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [016-two-dimensional-short-distance-spacetime-makes-p-vanish-as-0-try1.lean](016-two-dimensional-short-distance-spacetime-makes-p-vanish-as-0-try1.lean)

## Result
In any World where the spectral dimension falls to 2 at short distances, the return probability grows more slowly than in four dimensions as the diffusion time shrinks:

  σ² · P(σ) → 0 as σ → 0⁺.

In flat 4D space P(σ) ∝ σ⁻², so σ²·P(σ) tends to a nonzero constant. That constant is the leading heat-kernel coefficient in four dimensions, the volume term that sets the strongest (quartic) short-distance divergence. The hypothesis forces this coefficient to vanish, even though the World is assumed to be classical and 4-dimensional at long distances.

## How it follows from the hypothesis
1. Because d_S(σ) → 2 < 3, there is an ε > 0 with d_S(σ) < 3 for every σ in (0, ε).
2. Let G(σ) = σ³·P(σ)². The product rule and the identity d_S·P = -2σP' give G'(σ) = σ²P(σ)²·(3 - d_S(σ)) (`G_deriv`).
3. On (0, ε) that derivative is nonnegative, so G is monotone on (0, ε) (`G_mono`).
4. Fix c in (0, ε) and let K = G(c). For 0 < σ < c we have (σ²P(σ))² = σ·G(σ) ≤ σ·K.
5. Since σ²P(σ) > 0, this gives 0 ≤ σ²P(σ) ≤ √(σK). The bound √(σK) tends to 0, and the squeeze theorem finishes the proof.

## Why the hypothesis is needed
The world w2 has P(σ) = σ⁻², so it stays 4-dimensional at every scale. There σ²P(σ) = 1 for all σ > 0, so the limit is 1, not 0. The `ir_four` assumption alone therefore cannot give the result: the short-distance drop in dimension is what pushes the 4D volume coefficient to zero. The converse is false, because a short-distance dimension of 3 would also give the result, so no `reverse` theorem is offered.

```lean
/-- The leading four-dimensional heat-kernel coefficient vanishes:
`σ² P(σ) → 0` as the diffusion time `σ → 0⁺`. -/
def Result (w : World) : Prop :=
  Filter.Tendsto (fun σ : ℝ => σ ^ 2 * w.P σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** Result says exactly σ²·P(σ) → 0 as σ → 0⁺, and the English title and statement say the same thing. The extra prose is commentary, not part of the claim. It calls the limit "the leading 4D heat-kernel coefficient", says that coefficient is "forced to vanish", and says a d_S = 3 limit would also work. None of this adds to what is proved. One caution: calling the limit a heat-kernel coefficient is misleading. On any real 4-manifold, a₀ is the volume and cannot vanish. The statement only says the short-distance scaling is not four-dimensional, so it should not be sold as a claim about Seeley–DeWitt coefficients.

**From the wild part.** No. The hypothesis is used, but only in a weakened and essentially definitional way:
- **It is the definition read back.** d_S = −2 d log P / d log σ is a log-derivative. Saying d_S → d_UV says P ~ σ^(−d_UV/2) up to sub-power corrections. So σ²P ~ σ^(2 − d_UV/2), which → 0 whenever d_UV < 4. The proof is the standard "bounded log-derivative gives a power-law bound" argument: the monotone function σ³P² plus a squeeze. That is undergraduate real analysis applied to the meaning of spectral dimension.
- **"Two" plays no role.** The proof only needs d_S < 3 near 0. The English admits this: d_UV = 3, or any value below 4 with a slightly different exponent, gives the same result. So the special content of the hypothesis is unused. Two dimensions, one space plus one time, and universality across quantum gravity programs all drop out. What is used is the much weaker idea that the UV dimension is below 4.
- **The modelling assumption is decorative.** `ir_four` is never used. The "even though it is 4D at long distances" framing adds nothing to the theorem.
- **It is a restatement.** "Return probability grows more slowly than σ⁻² at short distances" is close to a paraphrase of "UV spectral dimension < 4". It is a special case of the hypothesis, not a consequence that rests on it.

**Novelty.** Known. The literature already uses K(x,x;s) ~ s^(−d_S/2) at small diffusion time s as the working meaning of spectral dimension, and the related point that UV dimensional reduction softens short-distance divergences. Carlip's papers state both directly (the search snippet labels the variable σ, but that is Synge's world function; in Carlip's notation the diffusion time is s). Search used: "spectral dimension return probability P(σ) ~ σ^{-d_s/2} short distance dimensional reduction heat kernel UV divergence Carlip" (standard mode). Relevant sources:
- [Carlip, Spontaneous Dimensional Reduction in Short-Distance Quantum Gravity? (arXiv:0909.3329)](https://arxiv.org/pdf/0909.3329)
- [Carlip, Dimension and Dimensional Reduction in Quantum Gravity (arXiv:1904.04379)](https://ar5iv.arxiv.org/html/1904.04379)
- [Carlip, 2016 essay (arXiv:1605.05694)](https://ar5iv.labs.arxiv.org/html/1605.05694)
- [Carlip review (arXiv:1705.05417)](https://arxiv.org/abs/1705.05417)

**Verdict:** Not worth keeping. It is a correct but trivial weakening of the hypothesis's own definition and says nothing new about physics.
