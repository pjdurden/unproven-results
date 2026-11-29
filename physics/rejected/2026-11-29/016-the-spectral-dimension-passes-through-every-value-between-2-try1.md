# The spectral dimension passes through every value between 2 and 4

- Hypothesis: #16 Spacetime becomes two-dimensional at short distance ([file](../../hypotheses/016-spacetime-becomes-two-dimensional-at-short-distance.md), [Lean](../../formal/H016.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [016-the-spectral-dimension-passes-through-every-value-between-2-try1.lean](016-the-spectral-dimension-passes-through-every-value-between-2-try1.lean)

## Result

Assume a world's spectral dimension tends to 2 at short distances. It already tends to 4 at long distances by the setup. Then the dimension takes every value strictly between 2 and 4 at some diffusion scale σ > 0. So there is a scale where spacetime is exactly three-dimensional in the spectral sense. The same holds for d_S = 2.5, 3.7, and every other value in the interval.

This does not come from continuity. The model only says that `P` is differentiable, so `P'` and the spectral dimension `-2σP'/P` can be discontinuous. The proof uses the intermediate value property that every derivative has (Darboux's theorem).

## How it follows from the hypothesis

1. Fix c with 2 < c < 4. The hypothesis says d_S → 2 as σ → 0⁺. So there is a short scale σ₁ > 0 with d_S(σ₁) < c.
2. The modelling assumption says d_S → 4 as σ → ∞. So there is a long scale σ₂ > σ₁ with d_S(σ₂) > c.
3. Define F(σ) = -2 log P(σ) - c log σ for σ > 0. This makes sense because P > 0. By the chain rule, F'(σ) = -2P'(σ)/P(σ) - c/σ = (d_S(σ) - c)/σ.
4. So F'(σ₁) < 0 < F'(σ₂).
5. Darboux's theorem (Mathlib's `exists_hasDerivWithinAt_eq_of_gt_of_lt`) gives a σ in (σ₁, σ₂) with F'(σ) = 0. This step needs no continuity of F'.
6. Since σ > 0, F'(σ) = 0 means d_S(σ) = c.

## Why the hypothesis is needed

The world `w2` has P(σ) = σ⁻² and satisfies every assumption of `World`. Its spectral dimension is exactly 4 at every scale, so it never equals 3, and the Result fails. Without dimensional reduction at short distances, nothing forces the dimension to pass through any value below 4.

```lean
/-- Every effective dimension strictly between 2 and 4 is realised exactly at
some diffusion scale `σ > 0`. -/
def Result (w : World) : Prop :=
  ∀ c : ℝ, 2 < c → c < 4 → ∃ σ : ℝ, 0 < σ ∧ specDim w σ = c
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English matches Result: for every c with 2 < c < 4 there is some σ > 0 with d_S(σ) = c. The examples it adds (3, 2.5, 3.7) all fall inside the open interval. It adds no claim beyond Result.
- **FROM_WILD:** NO. The Result is an intermediate-value statement: if a derivative-type quantity starts at one value and ends at another, it takes every value in between. Darboux's theorem, applied to F = −2 log P − c log σ, is standard mathematics. The hypothesis is used only as a boundary value. The proof needs nothing more than "d_S drops below c somewhere at small σ", and any short-distance limit below 4 would give the same conclusion on its interval. Nothing specific to the value 2 or to dimensional reduction is used. The physics content comes down to "a quantity that runs from 2 to 4 passes through 3", which is a trivial consequence of the hypothesis plus the IR modelling assumption. The `w2` counterexample only shows that some endpoint other than 4 is needed, not that the wild part does real work. Making the result hold without continuity of P' is a nice technical touch, but physically every proposed P is smooth, so it adds no physical content.
- **NOVELTY:** KNOWN. The fact that d_S runs continuously from about 2 (or 3/2) in the UV to 4 in the IR, and so passes through every value in between, is the standard picture in the literature. CDT measurements fit it with the smooth curve D_S(σ) = 4.02 − 119/(54+σ), so the "passes through 3" statement is already visible in the original plots. Coumbe and Jurkiewicz describe d_S as "smoothly decreas[ing] from ∼4 … to ∼3/2". Carlip's review treats the flow as a continuous interpolation.
- **Searches:** I ran one query: "spectral dimension running smoothly from 2 to 4 interpolating causal dynamical triangulations d_S(σ) fit 4.02 - 119/(54+σ)".
- **Sources:**
  - [arXiv:2604.05641 (CDT review, Fig. 5 fit)](https://arxiv.org/pdf/2604.05641)
  - [Coumbe & Jurkiewicz, JHEP03(2015)151](https://link.springer.com/article/10.1007/JHEP03(2015)151)
  - [arXiv:1411.7712](https://ar5iv.labs.arxiv.org/html/1411.7712)
  - [Carlip, arXiv:1009.1136](https://arxiv.org/pdf/1009.1136)
  - [arXiv:2207.05117](https://ar5iv.arxiv.org/html/2207.05117)
- **Verdict:** Not worth keeping. The result is a math triviality with the hypothesis plugged in as an endpoint, and its content is already implicit in every running-dimension plot.
