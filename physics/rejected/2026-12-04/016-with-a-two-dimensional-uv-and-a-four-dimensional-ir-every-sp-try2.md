# With a two-dimensional UV and a four-dimensional IR, every spectral dimension between 2 and 4 occurs exactly at some scale

- Hypothesis: #16 Spacetime becomes two-dimensional at short distance ([file](../../hypotheses/016-spacetime-becomes-two-dimensional-at-short-distance.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [016-with-a-two-dimensional-uv-and-a-four-dimensional-ir-every-sp-try2.lean](016-with-a-two-dimensional-uv-and-a-four-dimensional-ir-every-sp-try2.lean)

## Result

Take any World that satisfies the hypothesis. Its spectral dimension tends to 2 as σ → 0⁺, and the model assumes it tends to 4 as σ → ∞. Then for every real c with 2 < c < 4 there is a diffusion scale σ > 0 where the spectral dimension is exactly c. In particular, there is a scale at which spacetime has spectral dimension exactly 3.

A plain continuity argument does not give this. The model never assumes that d_S is continuous, because `P'` is only required to be a derivative, and a derivative can be discontinuous. The proof uses Darboux's theorem instead: a derivative takes every value between any two of its values, even when it is not continuous.

## How it follows from the hypothesis

1. **Identity.** Fix c and set g_c(σ) = log P(σ) + (c/2) log σ for σ > 0. Its derivative is g_c'(σ) = P'(σ)/P(σ) + (c/2)σ⁻¹. A short calculation gives σ · g_c'(σ) = (c − d_S(σ))/2 (`logDeriv_identity`).
2. **Sign.** Since σ > 0, the identity shows that d_S(σ) < c forces g_c'(σ) > 0, and d_S(σ) > c forces g_c'(σ) < 0 (`deriv_pos_of_lt`, `deriv_neg_of_gt`).
3. **UV side (uses the hypothesis).** d_S → 2 < c as σ → 0⁺, and the right-neighbourhood filter at 0 is nontrivial. So there is some a > 0 with d_S(a) < c, and therefore g_c'(a) > 0.
4. **IR side (uses `ir_four`).** d_S → 4 > c as σ → ∞. So there is some b > a with d_S(b) > c, and therefore g_c'(b) < 0.
5. **Differentiability.** g_c is differentiable on [a, b] ⊂ (0, ∞) with derivative g_c'. This follows from the chain rule for log ∘ P and the derivative of log.
6. **Darboux.** Mathlib's `exists_hasDerivWithinAt_eq_of_lt_of_gt` gives a σ in (a, b) where g_c'(σ) = 0.
7. **Conclusion.** Putting g_c'(σ) = 0 into the identity from step 1 gives d_S(σ) = c.

## Why the hypothesis is needed

The world `w2` has P = σ⁻². It satisfies every assumption of `World`, but its spectral dimension is 4 at every scale. It never reaches the value 3, so Result fails for it (`needs`).

The hypothesis fixes the lower end of the range. If the UV limit were some d* instead of 2, the same argument would only cover (d*, 4). For example, a UV limit of 3 would not force spectral dimension 2.5 to occur anywhere. The result needs both ends of the flow: the hypothesis at short distances and `ir_four` at long distances. Neither one alone is enough.

Limits of the claim:
* A UV limit below 2 gives the same conclusion. So the result shows only that the flow covers every value between 2 and 4. It does not show that the UV limit is exactly 2.
* The converse is false: Result does not imply the hypothesis.

```lean
/-- Every effective dimension strictly between the UV value 2 and the IR value 4
is realised exactly at some positive diffusion scale. -/
def Result (w : World) : Prop :=
  ∀ c : ℝ, 2 < c → c < 4 → ∃ σ : ℝ, 0 < σ ∧ specDim w σ = c
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The English says what Result says: every c strictly between 2 and 4 equals d_S(σ) at some σ > 0. The "in particular 3" line is a correct special case. The added caveats (a UV limit below 2 gives the same conclusion; the converse fails) take nothing away from the statement and add nothing to it.

**FROM_WILD.** This is the intermediate value theorem, applied through Darboux's theorem because d_S is not assumed continuous. All the depth is in standard real analysis. The hypothesis is used once, to produce a single point a where d_S(a) < c. Its content (that the UV limit is exactly 2, and that this structure is shared across approaches) plays no part. The write-up admits this: any UV behaviour that gets d_S below 2 somewhere gives the same conclusion, even without a limit.

So Result does not depend on dimensional reduction. It follows from "d_S is a log-derivative, it starts below c and ends above c." The physical content is zero: a smooth flow from 2 to 4 that passes through 3 is what everyone already draws. The `needs` example (w2, constant at 4) only shows that some lower endpoint is needed, which is trivial. The Darboux detail is technically neat, but it only fixes a gap in the modelling (no assumed continuity). It is not physics.

**NOVELTY.** Interpolating spectral-dimension profiles from 2 (UV) to 4 (IR) that pass through every value in between are standard in the literature:
- Calcagni writes an explicit formula, d_S(ℓ) = 4(α* + (ℓ/ℓ*)²)/(1 + (ℓ/ℓ*)²), fitted to causal dynamical triangulations with α* ≈ 1/2. [1205.5046](https://arxiv.org/pdf/1205.5046)
- Calcagni also gives a profile that rises monotonically from 2 to 4. [1204.2550](https://ar5iv.arxiv.org/html/1204.2550)
- Lauscher and Reuter get d_S = 2 at microscopic scales and 4 at macroscopic scales from asymptotic safety. [hep-th/0508202](https://ar5iv.arxiv.org/html/hep-th/0508202)

That every intermediate value occurs is immediate in all of these. Search query used: "spectral dimension interpolates continuously between 2 and 4 running spectral dimension flow".

**Verdict:** don't keep it. The result is a correct but trivial consequence of the intermediate value theorem.
