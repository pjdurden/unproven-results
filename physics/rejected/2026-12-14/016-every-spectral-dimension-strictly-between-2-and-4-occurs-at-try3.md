# Every spectral dimension strictly between 2 and 4 occurs at some diffusion scale

- Hypothesis: #16 Spacetime becomes two-dimensional at short distance ([file](../../hypotheses/016-spacetime-becomes-two-dimensional-at-short-distance.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [016-every-spectral-dimension-strictly-between-2-and-4-occurs-at-try3.lean](016-every-spectral-dimension-strictly-between-2-and-4-occurs-at-try3.lean)

## Result
Take a spacetime whose spectral dimension tends to 4 at long distances. If its spectral dimension also tends to 2 at short distances, then for every d with 2 < d < 4 there is a diffusion scale σ > 0 where the spectral dimension is exactly d. In particular, spacetime is exactly three-dimensional at some finite scale.

The model never assumes that d_S(σ) is continuous. It only requires P to be differentiable, so P' can be discontinuous. A general function can tend to 2 at one end and to 4 at the other and still skip values in between. So the plain intermediate-value theorem does not apply. The conclusion holds because the spectral dimension is a derivative: it is the log-log slope of the return probability. Darboux's theorem says derivatives take every intermediate value, even when they are discontinuous.

## How it follows from the hypothesis
1. **Log-scale reformulation.** Put F(t) = -2 log P(e^t). P is differentiable and positive, and exp is differentiable. By the chain rule, F'(t) = -2 e^t P'(e^t)/P(e^t) = d_S(e^t) for every real t. So on a log scale the spectral dimension is the derivative of a function (`hasDerivAt_logscale`).
2. **Long-distance input.** d_S → 4 as σ → ∞ and d < 4. So there is a σ₂ > 0 with d_S(σ₂) > d.
3. **Short-distance input (the hypothesis).** d_S → 2 as σ → 0⁺ and d > 2. So there is a σ₁ with 0 < σ₁ < σ₂ and d_S(σ₁) < d.
4. **Darboux.** On [log σ₁, log σ₂], F has derivative F'(t) = d_S(e^t), and F'(log σ₁) < d < F'(log σ₂). Darboux's theorem (Mathlib's `exists_hasDerivWithinAt_eq_of_gt_of_lt`) gives a t in between with F'(t) = d. Continuity of F' is not needed.
5. Then σ = e^t > 0 and d_S(σ) = d.

## Why the hypothesis is needed
The world w2 has P(σ) = σ⁻², so its spectral dimension equals 4 at every scale. It satisfies every assumption of `World`, but no scale has d_S = 3, so the Result fails there. The long-distance assumption alone cannot force any intermediate dimension. The short-distance value 2 supplies the lower endpoint for step 4.

The hypothesis alone is not enough either, because the proof also uses the long-distance value 4. The Result is a statement about the whole flow between the two regimes. It is not a rewriting of the short-distance limit.

```lean
/-- Every effective dimension strictly between 2 and 4 is realised exactly at some
diffusion scale `σ > 0`. -/
def Result (w : World) : Prop :=
  ∀ d : ℝ, 2 < d → d < 4 → ∃ σ : ℝ, 0 < σ ∧ specDim w σ = d
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The Lean `Result` says only that for every d in (2,4) there is some σ > 0 with specDim w σ = d. The English goes further: "In particular, spacetime is exactly three-dimensional at some finite scale." That treats spectral dimension 3 as spacetime being three-dimensional. The hypothesis text itself notes that "different definitions of dimension disagree," so this extra claim is not justified. The model also fixes no units or Planck scale, so "finite scale" means nothing more than σ > 0. Because the English claims more than the Lean, MATCH is NO.
- **FROM_WILD.** The proof is Darboux's theorem applied to F(t) = −2 log P(e^t), with one endpoint below d and one above. The hypothesis is used for only one thing: to supply some σ₁ where d_S(σ₁) < d. The specific claim (limit 2, Planck-scale reduction) plays no role. Any world where d_S drops below 3 at even one scale gives the same conclusion for d = 3. A world with d_S → 1, or one that merely dips below 2 once, also gives the full (2,4) range, and so does a world with liminf d_S < 2 as σ → 0⁺. So the wild content only acts as a boundary value for Darboux/IVT. The result is known mathematics (Darboux) plus the modelling assumption d_S → 4. The claim that continuity is not needed is a nice technical point, but it is a fact about derivatives, not about quantum gravity.
- **Physics value.** Every model in this literature has a smooth, usually monotone flow of d_S(σ) from about 2 to 4. Examples are the CDT fit d_S(σ) = a − b/(c+σ), asymptotic safety, Hořava–Lifshitz and causal sets. In all of them every intermediate value is reached trivially, and the literature routinely describes the flow as "smoothly decreasing" from 4 to about 2. Coumbe–Jurkiewicz even find a short-distance value of about 3/2. A physicist would not count "the flow passes through 3" as a result.
- **Novelty.** Searched for spectral dimension flowing continuously between 2 and 4 with intermediate values, in CDT and Carlip's work. The interpolation is implicit in every flow plot and fit function in the literature (CDT reviews; Coumbe–Jurkiewicz 2015; Carlip's review). I found no paper stating the Darboux version as a theorem, but its content is a standard property of the flows already reported.
- **Verdict.** Not worth keeping.

Sources:
- [Coumbe & Jurkiewicz, arXiv:1411.7712](https://arxiv.org/abs/1411.7712) / [JHEP03(2015)151](https://link.springer.com/article/10.1007/JHEP03(2015)151)
- [CDT review, arXiv:1905.08669](https://arxiv.org/pdf/1905.08669)
- [Spectral dimension flow on continuum random multigraph, arXiv:1209.4786](https://arxiv.org/pdf/1209.4786)
- [Dimensional reduction in multigraph ensembles of CDT, arXiv:1209.4798](https://arxiv.org/pdf/1209.4798)
- [CDT lattice review, arXiv:2604.05641](https://arxiv.org/pdf/2604.05641)
- [Carlip, arXiv:1705.05417](https://arxiv.org/abs/1705.05417)
