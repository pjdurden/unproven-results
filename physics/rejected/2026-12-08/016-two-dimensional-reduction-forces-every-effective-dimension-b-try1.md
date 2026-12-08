# Two-dimensional reduction forces every effective dimension between 2 and 4, including exactly 3

- Hypothesis: #16 Spacetime becomes two-dimensional at short distance ([file](../../hypotheses/016-spacetime-becomes-two-dimensional-at-short-distance.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [016-two-dimensional-reduction-forces-every-effective-dimension-b-try1.lean](016-two-dimensional-reduction-forces-every-effective-dimension-b-try1.lean)

## Result
Take any World whose spectral dimension falls to 2 at short distances. For every real number d with 2 < d < 4, there is a diffusion scale σ > 0 where the spectral dimension is exactly d. In particular, some scale has an effective dimension of exactly 3.

This does not assume that the spectral dimension depends continuously on scale. The model only says that P is differentiable, and P' can be discontinuous. The Darboux property of derivatives does the work that continuity would otherwise do.

## How it follows from the hypothesis
1. Reparametrise by logarithmic scale. Set g(t) = log P(e^t). By the chain rule, g has derivative gD(t) = P'(e^t) e^t / P(e^t) at every t (`logP_deriv`). The definition of the spectral dimension then gives d_S(e^t) = -2 gD(t) (`specDim_exp`). So the spectral dimension, read in log scale, is (up to the factor -2) a genuine derivative.
2. The Hypothesis gives d_S → 2 as σ → 0⁺. So for any d > 2 there is a σ₁ > 0 with d_S(σ₁) < d, which means gD(log σ₁) > -d/2.
3. The built-in assumption d_S → 4 as σ → ∞ gives a σ₂ > 0 with d_S(σ₂) > d, which means gD(log σ₂) < -d/2.
4. Darboux's theorem (`Set.OrdConnected.image_hasDerivWithinAt`) says the image of a derivative on ℝ is order-connected. So -d/2 = gD(t) for some t.
5. At σ = e^t > 0 we then have d_S(σ) = -2 · (-d/2) = d.

## Why the hypothesis is needed
In the world w2 (P = 1/σ²), spacetime has spectral dimension exactly 4 at every scale. It satisfies every World axiom but never takes the value 3, so the Result fails there. The long-distance limit of 4 alone forces nothing below 4. The short-distance value of 2 is what makes all the intermediate dimensions appear.

```lean
/-- Every effective dimension strictly between 2 and 4 is realised exactly at some
diffusion scale. -/
def Result (w : World) : Prop :=
  ∀ d : ℝ, 2 < d → d < 4 → ∃ σ : ℝ, 0 < σ ∧ specDim w σ = d
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English text says the same thing as `Hypothesis → Result`: if d_S → 2 as σ → 0⁺, then every d with 2 < d < 4 is hit exactly at some σ > 0, so d = 3 is one of them. It is also right that continuity of d_S is not assumed and Darboux's theorem covers for it. It does not overclaim.
- **FROM_WILD ,  NO. The result is just the intermediate value theorem, not physics.** Any function that is a derivative (up to a constant) takes every value between its two limits. Here those limits are 2 from the hypothesis and 4 from the built-in `ir_four` assumption. The "wild" part of the hypothesis is used only as "the short-distance limit is below d". The specific value 2 does nothing:
  - Any short-distance limit below 3 gives "exactly 3 at some scale".
  - Any limit L gives every value in (L, 4).
  
  None of the physics content of the hypothesis is used: that this is quantum gravity, that the limit is universal across programs, or that it means one space and one time dimension. The w2 counterexample only shows the hypothesis is needed for the theorem to hold. It does not show the theorem says anything about it. Physically, the result is also built into every published running-dimension curve, since those curves go smoothly from about 4 down to about 2.
- **NOVELTY ,  KNOWN.** Ambjørn, Jurkiewicz and Loll (2005) report that the CDT spectral dimension "decreases smoothly from four to a value of around two", which already contains the result. Their fit has the form d_S(σ) = a − b/(c + σ). That is the same form as the witness w1 here (4 − 2/(1+σ)), though my search did not confirm their exact constants. Darboux and the intermediate value theorem are textbook results.
- **Searches:** "spectral dimension of the universe scale dependent Ambjorn Jurkiewicz Loll".
- **URLs:**
  - [hep-th/0505113 (abstract)](https://www.arxiv.org/abs/hep-th/0505113)
  - [hep-th/0505113 (PDF)](https://arxiv.org/pdf/hep-th/0505113)
  - [ar5iv version](https://ar5iv.labs.arxiv.org/html/hep-th/0505113)
  - [arXiv:1812.09331](https://arxiv.org/pdf/1812.09331)
  - [JHEP03(2015)151 (Coumbe–Jurkiewicz, d_S → ~3/2)](https://link.springer.com/content/pdf/10.1007/JHEP03(2015)151.pdf)
  - [arXiv:0902.3657](https://www.arxiv.org/pdf/0902.3657)
- **Verdict:** Not worth keeping. It is a correct but trivial theorem of real analysis dressed up as a consequence of dimensional reduction.
