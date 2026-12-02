# Two-dimensional short-distance spacetime makes the proper-time UV divergence of the return probability exactly logarithmic

- Hypothesis: #16 Spacetime becomes two-dimensional at short distance ([file](../../hypotheses/016-spacetime-becomes-two-dimensional-at-short-distance.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [016-two-dimensional-short-distance-spacetime-makes-the-proper-ti-try3.lean](016-two-dimensional-short-distance-spacetime-makes-the-proper-ti-try3.lean)

## Result

In the proper-time (heat-kernel) representation, the coincident-point propagator is built from the return probability as G(x,x) = ∫ P(σ) dσ. Its ultraviolet behaviour comes from the region σ → 0⁺. To measure how strong that divergence is, weight the integrand by a power of proper time and look at σ^a P(σ). The question is for which a the integral over 0 < σ < 1 is finite.

If the spectral dimension tends to 2 as σ → 0⁺, then for every real a:

* if a > 0, σ^a P(σ) is integrable on (0,1). Any positive power of proper time, however small, makes the short-distance region finite.
* if a < 0, σ^a P(σ) is not integrable on (0,1).

So the threshold sits exactly at a = 0. The UV divergence is at most marginal, as in a two-dimensional theory. In a world that stays four-dimensional (P ∝ σ^(-2)), the weighted integral diverges for every a ≤ 1. This is the familiar quadratic divergence. The value 2 itself fixes where the cutoff sits: if the short-distance dimension were D, the threshold would be at a = D/2 - 1.

## How it follows from the hypothesis

1. (`sd_mul`) The definition d_S = -2σP'/P gives the identity d_S(σ)·P(σ) = -2σP'(σ).
2. (`hderiv`) For any exponent b, h_b(σ) = σ^b P(σ) has derivative σ^(b-1)·P(σ)·(2b - d_S(σ))/2. So h_b rises where d_S < 2b and falls where d_S > 2b.
3. (`upper`, `lower`) By the mean value theorem, if d_S < 2b on (0,s₀), then σ^b P(σ) ≤ s₀^b P(s₀) for all 0 < σ ≤ s₀. If instead d_S > 2b on (0,s₀), the inequality reverses.
4. (`near`) The hypothesis d_S → 2 as σ → 0⁺ gives, for each ε > 0, a scale s₀ ≤ 1 with |d_S - 2| < ε on (0,s₀).
5. (`rpow_Ioo_iff`) The power σ^r is integrable on (0,t) exactly when r > -1.
6. (`main`, case a > 0) Take ε = a and b = 1 + a/2, so d_S < 2 + a = 2b near 0. By step 3, σ^a P ≤ C·σ^(a/2 - 1) on (0,s₀). This bound is integrable by step 5. On [s₀,1], P is continuous, so the integrand is integrable on that compact interval. The two pieces cover (0,1).
7. (`main`, case a < 0) Take ε = -a and b = 1 + a/2, so d_S > 2 + a = 2b near 0. By step 3, σ^a P ≥ m·σ^(a/2 - 1) with m > 0 on (0,s₀). If σ^a P were integrable on (0,1), then σ^(a/2 - 1) would be integrable on (0,s₀). Step 5 rules that out, because a/2 - 1 < -1.

## Why the hypothesis is needed

The world `w2` has P(σ) = σ^(-2), and its spectral dimension is 4 at every scale. It satisfies every assumption built into `World`. There σ^(1/2) P(σ) = σ^(-3/2), which is not integrable on (0,1), so the result fails at a = 1/2. Without short-distance reduction, the proper-time divergence is power-like rather than marginal.

```lean
/-- The proper-time weighted return probability `σ^a · P(σ)`, the integrand of
the coincident-point propagator with a power-law proper-time weight. -/
def weighted (w : World) (a σ : ℝ) : ℝ := σ ^ a * w.P σ

/-- The short-distance (UV) divergence of `∫ P(σ) dσ` is exactly marginal:
any positive power of proper time makes it finite on `(0,1)`, any negative
power keeps it infinite. -/
def Result (w : World) : Prop :=
  ∀ a : ℝ, (0 < a → MeasureTheory.IntegrableOn (weighted w a) (Set.Ioo 0 1)) ∧
    (a < 0 → ¬ MeasureTheory.IntegrableOn (weighted w a) (Set.Ioo 0 1))
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claims more than `Result` proves.
  - The title says the proper-time UV divergence is "exactly logarithmic." `Result` only says that σ^a·P is integrable for a > 0 and not integrable for a < 0. It says nothing about a = 0. Knowing that d_S → 2 only tells you that P(σ) = σ^(-1)·L(σ), where L varies slowly. Depending on L, ∫₀¹ P dσ can converge or diverge. So the claim that the divergence at a = 0 is exactly logarithmic is neither proved nor true in general. Even "at most marginal" is a reading of the threshold, not a statement the theorem makes.
  - Three other English claims are not in `Result`: that w2 diverges for every a ≤ 1, that a short-distance dimension D gives a threshold at a = D/2 − 1, and the "familiar quadratic divergence." They may be correct, but nothing here proves them.
- **FROM_WILD.** The hypothesis is used in a real way, not as decoration, but `Result` is essentially a restatement of it in another form.
  - d_S → 2 means d log P / d log σ → −1. Integrability of σ^a·P near 0 is decided by the exponent a minus that log-slope, so a threshold at a = 0 is just the log-slope −1 written as an integral test.
  - The proof is the standard chain: regular-variation-style bounds via the mean value theorem, then the p-integral test. Swap 2 for any D and the threshold becomes D/2 − 1 with the same argument. Nothing in it depends on what is wild about the hypothesis (shared structure across quantum gravity programs, one space and one time dimension). It is known mathematics applied to an assumed exponent.
- **NOVELTY.** The physics is already in Carlip's own papers. He derives the heat kernel K ~ s^(−d_S/2) at short distance, notes that the propagator is its Laplace transform, and concludes that d_S = 2 gives a logarithmic short-distance propagator, "characteristic of a two-dimensional field theory." This is the very paper cited as the source of the hypothesis. The only new piece is a power-weighted integrability threshold, which is a routine and weaker reformulation of that result.
- Search: "spectral dimension two short distance propagator logarithmic UV divergence heat kernel Carlip".
- Verdict: not worth keeping. The headline overclaims what was proved, and what was proved is a direct consequence of the definition of spectral dimension that the literature already states.

Sources:
- [Carlip, arXiv:0909.3329](https://arxiv.org/pdf/0909.3329)
- [Carlip, The Small Scale Structure of Spacetime, arXiv:1009.1136](https://arxiv.org/pdf/1009.1136)
- [Calcagni et al., Quantum spectral dimension in QFT, arXiv:1408.0199](https://ar5iv.arxiv.org/html/1408.0199)
- [Dimensional reduction in causal set gravity, arXiv:1506.08775](https://arxiv.org/pdf/1506.08775)
