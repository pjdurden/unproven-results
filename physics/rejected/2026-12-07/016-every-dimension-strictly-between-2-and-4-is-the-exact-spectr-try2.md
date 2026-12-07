# Every dimension strictly between 2 and 4 is the exact spectral dimension at some scale

- Hypothesis: #16 Spacetime becomes two-dimensional at short distance ([file](../../hypotheses/016-spacetime-becomes-two-dimensional-at-short-distance.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [016-every-dimension-strictly-between-2-and-4-is-the-exact-spectr-try2.lean](016-every-dimension-strictly-between-2-and-4-is-the-exact-spectr-try2.lean)

## Result
Take a world that is two-dimensional at short distance and four-dimensional at long distance. Then every value d with 2 < d < 4 is the exact spectral dimension at some finite diffusion scale σ > 0. In particular, at some scale spacetime is exactly three-dimensional.

The model only assumes that P is differentiable. It assumes nothing about continuity of P' or of d_S. So d_S could in principle jump over intermediate values, and the result says it cannot. The flow from 2 to 4 has no gaps.

## How it follows from the hypothesis
1. Fix d in (2, 4). Define g(σ) = -log P(σ) - (d/2) log σ on σ > 0. By the chain rule, g has derivative g'(σ) = -P'(σ)/P(σ) - (d/2)/σ at every σ > 0 (lemma `gW_deriv`).
2. Algebra gives g'(σ) = (d_S(σ) - d)/(2σ) (lemma `gW'_eq`). So the sign of g' is the sign of d_S - d, and g' vanishes exactly where d_S = d.
3. The hypothesis says d_S → 2 as σ → 0⁺. Since 2 < d, there is some a > 0 with d_S(a) < d, so g'(a) < 0.
4. The long-distance assumption says d_S → 4 as σ → ∞. Since d < 4, there is some b > a with d_S(b) > d, so g'(b) > 0.
5. Darboux's theorem says derivatives have the intermediate value property even when they are not continuous (Mathlib's `exists_hasDerivWithinAt_eq_of_gt_of_lt`). It gives a c in (a, b) with g'(c) = 0.
6. Since 2c ≠ 0, step 2 gives d_S(c) = d, with c > 0.

## Why the hypothesis is needed
The world w2 with P(σ) = 1/σ² satisfies every axiom of `World`, and its d_S equals 4 at every scale. So it is never three-dimensional, and Result fails at d = 3.

The specific value "two" matters. If the short-distance dimension is some L instead, the same argument only reaches the values in (L, 4). Covering the whole interval (2, 4) needs a short-distance limit of at most 2. The long-distance condition `ir_four` is also used, in step 4.

```lean
/-- Every dimension strictly between 2 and 4 is realised exactly as the spectral
dimension at some finite diffusion scale `σ > 0`. -/
def Result (w : World) : Prop :=
  ∀ d : ℝ, d ∈ Set.Ioo (2:ℝ) 4 → ∃ σ : ℝ, 0 < σ ∧ specDim w σ = d
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement says the same thing as `Result` under Hypothesis + `ir_four`: every d in (2,4) equals d_S(σ) at some σ > 0. One side remark overreaches a little. It says covering (2,4) "needs" a short-distance limit of at most 2. In fact a d_S whose liminf at 0⁺ is ≤ 2 would also cover the interval with no limit at all. That remark is commentary, not part of the claim, so it doesn't change the verdict.
- **Not from the wild part.** Once you allow "d_S → 2 at 0⁺ and → 4 at ∞", the result is just the intermediate value property. The one technical point is that d_S need not be continuous. Darboux handles that, because d_S − d equals 2σ·g′ for g = −log P − (d/2)log σ. That is a neat trick but standard analysis. It is not physics.
- The physical content of the hypothesis isn't used. Nothing depends on universality across programs, on "one space plus one time dimension", or on the Planck scale. All that matters is that the UV value sits below d. With any UV limit L the same proof covers (L,4), and the English text admits this.
- So the result is a corollary of the boundary values, not a consequence of the wild claim. It amounts to "if a function goes from 2 to 4 it passes through 3".
- Even the "no gaps" angle adds nothing physically. Every model in this literature (CDT fits, asymptotic safety, Hořava–Lifshitz, the Carlip review) already has a smooth, monotone running d_S. Everyone there takes the flow through intermediate values for granted, and the RG literature even describes intermediate plateaus, e.g. a semiclassical regime with its own value of d_S.
- Hostile verdict: correct, but trivial. Not worth keeping.

Sources:
- [Coumbe & Jurkiewicz, arXiv:1411.7712](https://arxiv.org/abs/1411.7712) / [ar5iv](https://ar5iv.labs.arxiv.org/html/1411.7712) / [JHEP03(2015)151](https://link.springer.com/article/10.1007/JHEP03(2015)151)
- [Reuter & Saueressig, Quantum Einstein Gravity, arXiv:1202.2274](https://arxiv.org/pdf/1202.2274)
- [Becker & Reuter, arXiv:1404.4537](https://arxiv.org/pdf/1404.4537)
- [Reuter & Saueressig, Fractal space-times under the microscope, arXiv:1110.5224](https://arxiv.org/pdf/1110.5224)
- [Asymptotic Safety, Fractals, and Cosmology, arXiv:1205.5431](https://arxiv.org/pdf/1205.5431)
- [Carlip, arXiv:1705.05417](https://arxiv.org/abs/1705.05417)
