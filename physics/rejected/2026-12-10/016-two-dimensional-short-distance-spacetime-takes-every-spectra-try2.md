# Two-dimensional short-distance spacetime takes every spectral dimension between 2 and 4 at some scale

- Hypothesis: #16 Spacetime becomes two-dimensional at short distance ([file](../../hypotheses/016-spacetime-becomes-two-dimensional-at-short-distance.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [016-two-dimensional-short-distance-spacetime-takes-every-spectra-try2.lean](016-two-dimensional-short-distance-spacetime-takes-every-spectra-try2.lean)

## Result
Take a world whose effective (spectral) dimension falls to 2 at short distances and, as `World` already assumes, rises to 4 at long distances. Then for every real number v with 2 < v < 4 there is a diffusion scale σ > 0 where the spectral dimension equals v exactly. In particular, at some scale spacetime is exactly three-dimensional.

What makes this non-trivial is that nothing makes d_S(σ) continuous. A `World` only requires P to be differentiable. P' can be discontinuous, so d_S = -2σP'/P can jump. Since there is no continuity, the intermediate value theorem cannot be used. The proof gets "no jumps over values" from Darboux's theorem instead.

## How it follows from the hypothesis
1. Change to the log-scale variable t = log σ and set f(t) = -2 log P(e^t). By the chain rule, f'(t) = -2 e^t P'(e^t) / P(e^t) = d_S(e^t). So the spectral dimension, read on the log scale, is the derivative of a differentiable function. This uses only `P_pos` and `P_deriv`.
2. Fix v in (2,4). The hypothesis says d_S → 2 < v as σ → 0⁺. So there is a scale σ₁ > 0 with d_S(σ₁) < v.
3. The long-distance assumption says d_S → 4 > v as σ → ∞. So there is a scale σ₂ > σ₁ with d_S(σ₂) > v.
4. Apply Darboux's theorem (`exists_hasDerivWithinAt_eq_of_gt_of_lt`) to f on [log σ₁, log σ₂]. The derivative goes from below v to above v, so it equals v at some interior t. Then σ = e^t is a scale with d_S(σ) = v.

## Why the hypothesis is needed
The world `w2`, with P = σ⁻², meets every condition of `World` and has d_S ≡ 4 at every scale. It never reaches 3, so the Result fails for it (`needs`, using v = 3). Without the short-distance drop there is no scale below v, and Darboux's theorem has nothing to work with. The result needs both ends: the drop to 2 below and the classical value 4 above. It covers exactly the window (2,4) that lies between them.

```lean
/-- Every intermediate effective dimension is realised: for each `v` strictly
between 2 and 4 there is a diffusion scale at which the spectral dimension
equals `v` exactly (e.g. spacetime is exactly 3-dimensional at some scale). -/
def Result (w : World) : Prop :=
  ∀ v : ℝ, 2 < v → v < 4 → ∃ σ : ℝ, 0 < σ ∧ specDim w σ = v
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English claim says the same as `Result`. For every v in (2,4) there is a σ > 0 with d_S(σ) = v exactly. The claim adds nothing beyond that.
- **From the wild part:** This is an intermediate-value statement. It follows from known mathematics (Darboux's theorem on the log-scale derivative) and the modelling assumption `ir_four`.
  - The hypothesis is used only to get one scale where d_S < v. The specific value 2 plays no real role. Any world whose short-distance limit is at or below 2 would give the same window, and a short-distance limit at some value a < 4 gives the same result on (a,4).
  - The Darboux step, used because P' might be discontinuous, is a technical detail of the formal model and not physics. In every model in the literature d_S is smooth, and the ordinary intermediate value theorem already gives the result.
  - So the Result is "a function that runs from 2 to 4 takes every value in between". That restates the hypothesis plus the modelling assumption and contains no new physical content.
- **Novelty:** The claim that d_S passes continuously through every value from about 2 at short distances to 4 at long distances is the standard "running spectral dimension" picture. It goes back to Ambjørn–Jurkiewicz–Loll in 2005, which was before Carlip, and to Lauscher–Reuter in asymptotic safety.
  - Ambjørn, Jurkiewicz, Loll 2005 (fit curve d_S(σ) = a − b/(σ+c), the same functional form as w1 here): https://arxiv.org/abs/hep-th/0505113
  - Hořava, spectral dimension at a Lifshitz point: https://arxiv.org/abs/0902.3657
  - Coumbe & Jurkiewicz 2015 (short-distance value near 3/2 rather than 2): https://arxiv.org/abs/1411.7712
  - Carlip review: https://arxiv.org/abs/1705.05417
- **Verdict:** Don't keep it. It is calculus applied on top of the hypothesis, and the physical content is already well known.
