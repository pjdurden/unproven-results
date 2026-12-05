# Two-dimensional spectral dimension at short distance makes the return probability diverge, but far more slowly than in four dimensions

- Hypothesis: #16 Spacetime becomes two-dimensional at short distance ([file](../../hypotheses/016-spacetime-becomes-two-dimensional-at-short-distance.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [016-two-dimensional-spectral-dimension-at-short-distance-makes-t-try1.lean](016-two-dimensional-spectral-dimension-at-short-distance-makes-t-try1.lean)

## Result
Take a spacetime whose spectral dimension falls to 2 at short diffusion times. Two things then hold for its heat-kernel return probability `P(σ)`:
1. `P(σ) → +∞` as `σ → 0⁺`. A walker that has diffused for a very short time is found back at its starting point with unboundedly large probability density.
2. `σ² P(σ) → 0` as `σ → 0⁺`. This divergence is strictly weaker than the four-dimensional law `P ∝ σ⁻²`. A classical 4D spacetime keeps `σ² P(σ)` at a fixed nonzero value, but here that quantity vanishes.

The result follows from the limit of a logarithmic derivative, with no closed form for `P` required.

## How it follows from the hypothesis
1. **Window (`key_window`).** Because `d_S(σ) → 2`, there is a `u > 0` such that `1 < d_S(σ) < 3` for every `σ ∈ (0, u)`.
2. **Key identity (`sP'`).** For `σ > 0`, the definition `d_S = -2σP'/P` together with `P > 0` gives `σ P'(σ) = -d_S(σ) P(σ) / 2`.
3. **Increasing quantity (`g_mono`).** Let `g(σ) = σ³ P(σ)²`. Then `g' = 3σ²P² + 2σ³PP'`, and by step 2 this equals `σ² P² (3 - d_S)`. On `(0, u)` we have `d_S < 3`, so `g' ≥ 0`. The mean value theorem then makes `g` monotone on `(0, u)`.
4. **Decreasing quantity (`h_anti`).** Let `h(σ) = σ P(σ)²`. Then `h' = P² + 2σPP' = P² (1 - d_S)`. On `(0, u)` we have `d_S > 1`, so `h' ≤ 0`, which makes `h` antitone on `(0, u)`.
5. **Divergence.** Fix some `s ∈ (0, u)`. For `σ < s`, step 4 gives `σ P(σ)² ≥ c := s P(s)² > 0`. Given a bound `M > 0`, take `σ < min(s, c/M²)`. Then `σ M² < c ≤ σ P²`, so `P(σ) > M`. This shows `P → ∞`.
6. **Weaker than 4D.** For `σ < s`, step 3 gives `σ³ P(σ)² ≤ C := s³ P(s)²`. So `(σ² P)² = σ · σ³ P² ≤ C σ → 0`, and squeezing gives `(σ²P)² → 0`. Since `σ² P > 0`, applying `√` gives `σ² P → 0`.

## Why the hypothesis is needed
The four-dimensional world `w2` (`P = 1/σ²`, so `d_S ≡ 4`) meets every assumption in `World`, but `σ² P(σ) = 1` for all `σ > 0`. That does not tend to 0, so the Result fails there.

Each half of the argument uses one side of the window `1 < d_S < 3`, and that window exists only because the short-distance limit is 2:
- the lower edge (`d_S > 1`) drives the divergence;
- the upper edge (`d_S < 3`) drives the sub-4D growth.

```lean
/-- Short-distance behaviour of the return probability: it diverges, but `σ² P(σ) → 0`,
i.e. strictly slower than the classical 4-dimensional law `P ∝ σ⁻²`. -/
def Result (w : World) : Prop :=
  Filter.Tendsto w.P (nhdsWithin (0:ℝ) (Set.Ioi 0)) Filter.atTop ∧
  Filter.Tendsto (fun σ => σ ^ 2 * w.P σ) (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim says exactly what `Result` says: (1) `P → +∞` as σ→0⁺ and (2) `σ²P → 0` as σ→0⁺. Nothing extra is claimed. The "why the hypothesis is needed" section is a correct side remark about `w2` and is not part of the claim.
- **FROM_WILD: NO.** The proof does use the hypothesis, but only as a weakened restatement of it. By definition d_S = −2 d log P/d log σ. So saying d_S → 2 is the same as saying P(σ) = σ^{−1}·L(σ) with L slowly varying, which is the basic regular-variation consequence of a log-derivative limit. `Result` only keeps the much weaker statement "1 < d_S < 3 near 0". Three things show the "2" does no real work:
  - The proof would go through unchanged for any limit d ∈ (1, 3).
  - Part 1 alone holds for any limit d > 0, and part 2 alone holds for any d < 4.
  - The modelling assumption `ir_four` is never used, so nothing ties the result to "falls from 4 to 2".

  The physics content is "P diverges, but more slowly than σ⁻²", which is just a restatement of "the short-distance spectral dimension is below 4 and above 0". It is a weaker consequence of the definition and adds no new consequence of dimensional reduction. Under the rubric (a restatement, weakening or special case following from known mathematics) the answer is NO.
- **NOVELTY: KNOWN.** The scaling K(x,x;s) ∼ (4πs)^{−d_S/2} is how the spectral dimension is defined throughout this literature. For d_S = 2 that gives P ∼ σ⁻¹, which diverges more slowly than the 4D law σ⁻². Carlip states this directly and also discusses the consequence that the propagator becomes ln σ at short distances. The proof route through the monotone quantities σ³P² and σP² is a tidy elementary argument, but its conclusion is textbook.
- **Verdict:** not worth keeping. It is a correct but trivial weakening of the definition. A result that used the "2" in an essential way would be worth more, for example log behaviour of the Laplace-transformed propagator, or something that needs both `ir_four` and the UV limit, such as forcing d_S to be non-monotone or to cross 3 somewhere.
- **Search:** "spectral dimension 2 short distance heat kernel return probability σ^{-d_s/2} Carlip dimensional reduction".

Sources:
- [Carlip, arXiv:0909.3329](https://arxiv.org/pdf/0909.3329)
- [Carlip, "Dimension and Dimensional Reduction in Quantum Gravity", arXiv:1904.04379](https://ar5iv.arxiv.org/html/1904.04379)
- [Carlip, arXiv:1705.05417](https://arxiv.org/abs/1705.05417)
- [CDT review, arXiv:1905.08669](https://arxiv.org/pdf/1905.08669)
- [Dimensional reduction in causal set gravity, arXiv:1506.08775](https://arxiv.org/pdf/1506.08775)
- [Spectral Dimension from Nonlocal Dynamics on Causal Sets, arXiv:1507.00330](https://arxiv.org/pdf/1507.00330)
