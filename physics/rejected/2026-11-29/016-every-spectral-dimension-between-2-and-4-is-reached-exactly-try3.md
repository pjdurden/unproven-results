# Every spectral dimension between 2 and 4 is reached exactly at some diffusion scale

- Hypothesis: #16 Spacetime becomes two-dimensional at short distance ([file](../../hypotheses/016-spacetime-becomes-two-dimensional-at-short-distance.md), [Lean](../../formal/H016.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [016-every-spectral-dimension-between-2-and-4-is-reached-exactly-try3.lean](016-every-spectral-dimension-between-2-and-4-is-reached-exactly-try3.lean)

## Result

Take any spacetime whose spectral dimension tends to 2 at short distances and to 4 at long distances. Then every value c strictly between 2 and 4 is the exact spectral dimension at some diffusion time σ > 0. For example, there is a scale where spacetime is exactly three-dimensional, and one where it is exactly 2.5-dimensional.

This is not just the intermediate value theorem. The model only asks that P be differentiable, and P' can be discontinuous. So d_S(σ) = -2σP'(σ)/P(σ) does not have to be continuous, and in principle it could jump over a value. The proof shows it cannot, because d_S is itself a derivative. Darboux's theorem says a derivative takes every intermediate value even when it is discontinuous.

## How it follows from the hypothesis

1. **Change to log variables.** Put σ = e^t and define g(t) = -2 log P(e^t). Positivity of P makes the log well defined. The chain rule with `P_deriv` gives g'(t) = -2 e^t P'(e^t)/P(e^t), which is d_S(e^t). So the spectral dimension, read in log time, is exactly the derivative of g (`logP_hasDeriv`).
2. **Short-distance side.** Fix c in (2,4). The hypothesis d_S → 2 as σ → 0⁺, together with 2 < c, gives a σ₀ > 0 with d_S(σ₀) < c. This is the only place the wild claim enters.
3. **Long-distance side.** The assumption `ir_four` (d_S → 4) and c < 4 give a σ₁ > σ₀ with d_S(σ₁) > c.
4. **Darboux.** On [log σ₀, log σ₁], g is differentiable with derivative t ↦ d_S(e^t). That derivative is below c at the left end and above c at the right end. Mathlib's Darboux theorem (`exists_hasDerivWithinAt_eq_of_gt_of_lt`, or as a fallback the order-connectedness of a derivative's image) gives a t with d_S(e^t) = c exactly. Take σ = e^t > 0.

## Why the hypothesis is needed

The world `w2`, with P(σ) = σ⁻², satisfies every assumption of the model, including the long-distance limit d_S → 4. But d_S ≡ 4 at every scale, so it never equals 3, and `Result` fails (`needs`). Without the short-distance drop, nothing forces any scale where the dimension is below 4. Only the hypothesis creates a scale with d_S below c, and Darboux then forces d_S to pass through c exactly.

```lean
/-- `-2 log P(e^s)`: the log return probability in logarithmic diffusion time. -/
def logP (w : World) (s : ℝ) : ℝ := -2 * Real.log (w.P (Real.exp s))

/-- The spectral dimension read in logarithmic diffusion time `s = log σ`. -/
def logSpec (w : World) (s : ℝ) : ℝ := specDim w (Real.exp s)

/-- Every dimension strictly between 2 and 4 is the exact spectral dimension
at some positive diffusion time. -/
def Result (w : World) : Prop :=
  ∀ c : ℝ, 2 < c → c < 4 → ∃ σ : ℝ, 0 < σ ∧ specDim w σ = c
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English says that if d_S → 2 as σ → 0⁺ and d_S → 4 as σ → ∞, then every c strictly between 2 and 4 equals d_S(σ) at some σ > 0. That is exactly what `Hypothesis w → Result w` says, and the English claims nothing beyond it. The examples (3 and 2.5) are just values of c.
- **FROM_WILD: NO.** The result follows from standard mathematics, and the wild claim does very little of the work.
  - **The hypothesis is barely used.** Its only job is to supply one scale σ₀ where d_S(σ₀) < c. Something much weaker would do the same job, for example "d_S dips below 4 somewhere", or `liminf_{σ→0⁺} d_S < c`. The specific claim that the dimension drops to two, the universal short-distance structure, adds nothing. Change the 2 to any other value below 4 and the proof works unchanged.
  - **The rest is a textbook theorem.** Given one point below c and one above, the conclusion is the Darboux/intermediate value theorem applied to g(t) = −2 log P(eᵗ). Its derivative is d_S(eᵗ) by definition, so d_S = −2 d log P / d log σ is a derivative for free.
  - **The "not just IVT" point is an artifact of the model.** It only matters because `World` allows P′ to be discontinuous. No heat kernel in the physics literature has that property: return probabilities are smooth (analytic, in fact) in σ, so the plain IVT already gives the result.
  - **No new physics follows.** "A function that runs from 2 to 4 hits 3" is trivial. `w2` only shows that some dip below 4 is needed, not that the claim of exactly 2 is.
- **NOVELTY: KNOWN.** The literature routinely describes the spectral dimension running continuously from about 2 at short scales to 4 at long scales. In CDT (causal dynamical triangulations) it rises monotonically from about 2 to about 4 as σ grows, and in higher-derivative models it interpolates continuously between the two. So every intermediate value is reached, implicitly and trivially. I found no paper stating it as a theorem, but there is nothing to state. One search: "spectral dimension running from 2 to 4 intermediate values interpolates continuously quantum gravity heat kernel".
- **Verdict: not worth keeping.** It is a corollary of Darboux's theorem with the wild hypothesis used only as a source of one point below c.

Sources:
- [Carlip, Spontaneous Dimensional Reduction in Short-Distance Quantum Gravity? (arXiv:0909.3329)](https://arxiv.org/pdf/0909.3329)
- [Renormalization of lattice-regularized QG II: CDT (arXiv:1406.4531)](https://arxiv.org/pdf/1406.4531)
- [Quantum spectral dimension in QFT (arXiv:1408.0199)](https://ar5iv.arxiv.org/html/1408.0199)
- [Evidence for Asymptotic Safety from Dimensional Reduction in CDT (arXiv:1411.7712)](https://ar5iv.labs.arxiv.org/html/1411.7712)
- [Diffusion in quantum geometry (arXiv:1204.2550)](https://ar5iv.arxiv.org/html/1204.2550)
