# With spectral dimension 2 at short distance, the return probability must diverge at short diffusion times

- Hypothesis: #16 Spacetime becomes two-dimensional at short distance ([file](../../hypotheses/016-spacetime-becomes-two-dimensional-at-short-distance.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [016-with-spectral-dimension-2-at-short-distance-the-return-proba-try1.lean](016-with-spectral-dimension-2-at-short-distance-the-return-proba-try1.lean)

## Result
Take any spacetime whose spectral dimension goes to 2 as the diffusion time σ goes to 0⁺. Then the diffusion return probability P (the heat-kernel trace) blows up at short diffusion times. Two things hold:

1. **Lower bound.** There are constants c > 0 and δ > 0 with σ · P(σ)² > c for all 0 < σ < δ. Equivalently, P(σ) > √(c/σ). So P grows at least as fast as σ^(-1/2).
2. **Divergence.** For every bound M there is a δ > 0 such that P(σ) > M for all 0 < σ < δ.

So a walker that starts near the Planck scale cannot have a finite short-time return probability. Dimensional reduction to 2 forces a divergence in the heat-kernel trace as the diffusion time goes to zero.

## How it follows from the hypothesis
1. The spectral dimension tends to 2 as σ → 0⁺, so it is eventually above 1. Turning that filter statement into a metric one gives an ε > 0 with d_S(σ) > 1 for all 0 < σ < ε.
2. Define h(σ) = σ · P(σ)². The product rule gives h'(σ) = P² + 2σPP' = P · (P + 2σP').
3. Since d_S = -2σP'/P > 1 and P > 0, multiplying through by P gives -2σP' > P, so P + 2σP' < 0. Because P > 0, this gives h'(σ) < 0 on (0, ε).
4. Fix s₀ = ε/2. For any 0 < σ < s₀, the mean value theorem on [σ, s₀] gives a point where h' equals the slope (h(s₀) - h(σ))/(s₀ - σ). That slope is negative, so h(σ) > h(s₀) = c > 0. This is part 1.
5. Given M, take σ < min(s₀, c/(M² + 1)) and suppose P(σ) ≤ M. Then σP² ≤ σM² < c, which contradicts step 4. So P(σ) > M. This is part 2.

## Why the hypothesis is needed
The world w3 has P(σ) = 1/(1 + σ²). Its spectral dimension is d_S = 4 - 4/(1 + σ²). This tends to 4 at long distances, so it is a valid `World`. At short distances, though, it tends to 0 rather than 2. Its return probability never exceeds 1, so it does not diverge, and the `Result` fails. Classical 4-dimensional behaviour at large scales therefore says nothing about short-time divergence. The short-distance claim is what forces it. The proof actually uses only that d_S stays above 1 near σ = 0, which d_S → 2 guarantees.

```lean
/-- The return probability diverges at short diffusion times, with the quantitative
bound `σ · P(σ)² > c`, i.e. `P(σ) > √(c/σ)`. -/
def Result (w : World) : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ σ : ℝ, 0 < σ → σ < δ → c < σ * (w.P σ * w.P σ)) ∧
  (∀ M : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ σ : ℝ, 0 < σ → σ < δ → M < w.P σ)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim agrees with `Result`. Part 1 is σ·P² > c on (0, δ), which is the same as P > √(c/σ). Part 2 says P goes to infinity as σ → 0⁺. Calling it a "finite short-time return probability" is loose wording, but it doesn't claim more than the Lean statement.
- **Not from the wild part.**
  - The proof only needs d_S > 1 near σ = 0, not d_S → 2, and the English text admits this. Nothing that is specific to "two dimensions" (one space and one time) gets used.
  - The step itself is basic calculus. Since d_S = −2 d log P / d log σ, a lower bound d_S > a > 0 integrates to P ≳ σ^(−a/2), which diverges. That follows from the definition of spectral dimension, not from new physics.
  - In physics terms the result is generic. The heat-kernel trace diverges as σ → 0 in ordinary classical 4D spacetime too (P ~ σ⁻², Weyl/heat-kernel asymptotics). Dimensional reduction to 2 actually makes the divergence weaker (σ⁻¹ instead of σ⁻²). So the result is not a consequence of the wild hypothesis. It holds in the boring case as well, and does so more strongly.
  - The w3 counterexample only shows that the IR-only `World` axioms don't force a divergence. It doesn't show that the hypothesis adds anything physical. w3 has d_S → 0 in the UV, which is not a physical spacetime.
  - The bound σ^(−1/2) is just what d_S > 1 gives, not the σ^(−1) that d_S = 2 itself implies. So the result is also a weakened special case of the standard relation P ∝ σ^(−d_S/2).
- **Novelty.** P(σ) ∝ σ^(−d_S/2) is the defining relation in this literature, and the short-time growth of the heat kernel is textbook.
  - Search run: "spectral dimension return probability P(σ) ~ σ^{-d_s/2} heat kernel diverges short diffusion time dimensional reduction".
  - Sources: [Carlip, arXiv:0909.3329](https://arxiv.org/pdf/0909.3329), [arXiv:1507.00330](https://arxiv.org/pdf/1507.00330), [arXiv:1408.0199](https://ar5iv.arxiv.org/html/1408.0199), [arXiv:1708.07445](https://arxiv.org/pdf/1708.07445), [arXiv:2112.01429](https://arxiv.org/pdf/2112.01429).
- **Verdict:** don't keep it. It's a correct but trivial consequence of the definition, and the wild part of the hypothesis is only decoration.
