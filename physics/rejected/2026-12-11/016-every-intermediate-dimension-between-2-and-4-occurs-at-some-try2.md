# Every intermediate dimension between 2 and 4 occurs at some scale

- Hypothesis: #16 Spacetime becomes two-dimensional at short distance ([file](../../hypotheses/016-spacetime-becomes-two-dimensional-at-short-distance.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [016-every-intermediate-dimension-between-2-and-4-occurs-at-some-try2.lean](016-every-intermediate-dimension-between-2-and-4-occurs-at-some-try2.lean)

## Result
If the spectral dimension tends to 2 at short distances, then for every real number d strictly between 2 and 4 there is a diffusion scale σ > 0 at which the spectral dimension is exactly d. In particular, at some finite scale spacetime is effectively three-dimensional.

This is not a continuity argument. `World` only assumes that P is differentiable, so P' and d_S(σ) = -2σP'/P may be discontinuous, and they can jump or oscillate. The result says that no such jump can skip a value between the ultraviolet dimension 2 and the infrared dimension 4. The mechanism is Darboux's theorem, applied to a logarithmic derivative that the hypothesis controls at one end and the infrared assumption controls at the other.

## How it follows from the hypothesis
1. Fix d with 2 < d < 4. Define h(σ) = log P(σ) + (d/2) log σ for σ > 0. Since P > 0 and P is differentiable, h is differentiable with h'(σ) = P'(σ)/P(σ) + d/(2σ) (lemma `logDer`).
2. Simple algebra gives h'(σ) = (d - d_S(σ)) / (2σ) (lemma `key`). So h' has the sign of d - d_S(σ).
3. The hypothesis says d_S → 2 < d as σ → 0⁺. So there is a scale a > 0 with d_S(a) < d, which means h'(a) > 0.
4. The infrared assumption says d_S → 4 > d as σ → ∞. So there is a scale b > a with d_S(b) > d, which means h'(b) < 0.
5. Darboux's theorem (`exists_hasDerivWithinAt_eq_of_lt_of_gt`) says a derivative takes every value between its endpoint values, even if it is discontinuous. So h'(c) = 0 for some c in (a, b).
6. By step 2, (d - d_S(c))/(2c) = 0 and c > 0, so d_S(c) = d.

## Why the hypothesis is needed
The world `w2` with P(σ) = σ^(-2) satisfies every axiom of `World`, and its spectral dimension is 4 at every scale. It never takes the value 3, so Result fails there. Without the ultraviolet drop there is no scale where d_S lies below the target value, and Darboux's theorem has nothing to work with. Result asks for every d in (2, 4), so it needs d_S to come arbitrarily close to 2 from below somewhere. Supplying exactly that is the job of the hypothesis.

```lean
/-- Every effective dimension strictly between the ultraviolet value 2 and the
infrared value 4 is realised exactly at some finite diffusion scale. -/
def Result (w : World) : Prop :=
  ∀ d : ℝ, 2 < d → d < 4 → ∃ σ : ℝ, 0 < σ ∧ specDim w σ = d
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches the Lean `Result`: every d in (2, 4) is d_S(σ) at some σ > 0. The English writes it as "Hypothesis → Result", which is what Lean checked. "Effectively three-dimensional" is just the d = 3 case, read as spectral dimension. The "not a continuity argument" comment is accurate, since only differentiability of P is assumed.
- **From the wild part: no.** This is the intermediate value property applied to the log-derivative of P (Darboux's theorem). The hypothesis only supplies one endpoint, a scale where d_S < d. The infrared axiom supplies the other.
  - Nothing specific to "spacetime is two-dimensional in the UV" is used. Any small-σ limit below 2 would give the same conclusion, for example 3/2 as in Coumbe–Jurkiewicz, or 0. Even a single scale where d_S ≤ 2 would do it.
  - So the physics content is: "if the dimension flows from 2 to 4, it passes through every value in between." That is a tautology of any flow, not a consequence of Planck-scale structure.
  - The w2 counterexample only shows that some lower endpoint is needed. It does not show that this particular hypothesis matters.
  - The Darboux framing is a nice technical touch, since it rules out jumps without assuming continuity. But physically, every heat-kernel return probability in the literature is smooth, so even this adds nothing.
- **Novelty: known.** The original CDT papers describe d_S as decreasing smoothly from about 4 to about 2. That smooth interpolation already contains this statement, and they also give fitted interpolating curves. Later work describes the same smooth flow (to about 3/2). Darboux's theorem for derivatives is textbook real analysis. My search didn't confirm the exact fit formula d_S(σ) = a − b/(c+σ), but the picture of a smooth flow through every intermediate dimension is standard.
  - Ambjørn–Jurkiewicz–Loll, "Spectral dimension of the universe is scale dependent": https://arxiv.org/abs/hep-th/0505113 ([ar5iv](https://ar5iv.labs.arxiv.org/html/hep-th/0505113))
  - Coumbe–Jurkiewicz, [JHEP03(2015)151](https://link.springer.com/article/10.1007/JHEP03(2015)151)
  - Related 2D CDT work: [arXiv:1412.3434](https://arxiv.org/pdf/1412.3434)
- **Verdict:** don't keep it. It's correct but trivial: an intermediate value property dressed up as a consequence of dimensional reduction.
