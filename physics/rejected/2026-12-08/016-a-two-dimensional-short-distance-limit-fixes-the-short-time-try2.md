# A two-dimensional short-distance limit fixes the short-time return probability at the 1/σ power law

- Hypothesis: #16 Spacetime becomes two-dimensional at short distance ([file](../../hypotheses/016-spacetime-becomes-two-dimensional-at-short-distance.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [016-a-two-dimensional-short-distance-limit-fixes-the-short-time-try2.lean](016-a-two-dimensional-short-distance-limit-fixes-the-short-time-try2.lean)

## Result

Assume the spectral dimension tends to 2 at short distances. Then, as the diffusion time σ → 0⁺, the return probability P(σ) behaves like σ^(-1) up to factors smaller than any power. Precisely:

- for every exponent a > 1, σ^a P(σ) → 0;
- for every exponent a < 1, σ^a P(σ) → +∞.

Some consequences, each a special case of this:
- a = 2: P(σ)/σ^(-2) → 0. At short times the walker returns infinitely less often than in any four-dimensional (σ^(-2)) world.
- a = 0: P(σ) → ∞. The return probability blows up at short times.
- Between those two cases, the exponent is pinned at exactly d/2 = 1. Nothing about the form of P is assumed: no power law, no fit, no regularity beyond being differentiable.

## How it follows from the hypothesis

1. Set H_b(σ) = log P(σ) + b log σ. Its derivative is P'/P + b/σ, and algebra turns this into (2b − d_S(σ))/(2σ) (`logH_hasDeriv`, `logH_deriv_eq`).
2. If d_S ≤ 2b on an interval (0, s₀), then H_b is monotone increasing there. If d_S ≥ 2b, then H_b is decreasing (`logH_mono`, `logH_anti`, both from the mean-value monotonicity theorems).
3. The hypothesis d_S → 2 gives an interval (0, s₀) on which d_S < a+1 (when a > 1), or on which d_S > a+1 (when a < 1) (`ev_lt`, `ev_gt`, `eventually_Ioo`).
4. Take b = (a+1)/2, which lies strictly between 1 and a. Steps 2 and 3 compare H_b(σ) with its value at s₀/2. This gives log(σ^a P) = H_b + (a−b) log σ, which is at most K + (a−b) log σ when a > 1 and at least K + (b−a)(−log σ) when a < 1.
5. log σ → −∞ as σ → 0⁺, so these bounds go to −∞ (a > 1) or +∞ (a < 1).
6. Exponentiating, using σ^a P = exp(log P + a log σ), gives σ^a P → 0 or σ^a P → ∞ (`exp_form`, `part_lo`, `part_hi`).

## Why the hypothesis is needed

The value 2 is what sets the critical exponent to 1. A short-distance limit of L would instead put the threshold at L/2. In the classical world w2 (P = σ^(-2), d_S ≡ 4, which satisfies the IR assumption), σ² P(σ) = 1 for all σ > 0, so the a = 2 clause fails (`needs`). The four-dimensional infrared behaviour plays no part in the argument. All the content comes from the short-distance limit.

```lean
/-- The short-time return probability scales exactly like `σ^(-1)` up to sub-power
corrections: suppressed by every `σ^a` with `a > 1`, and enhanced against every `σ^a`
with `a < 1`. -/
def Result (w : World) : Prop :=
  (∀ a : ℝ, 1 < a →
    Filter.Tendsto (fun σ : ℝ => σ ^ a * w.P σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
  (∀ a : ℝ, a < 1 →
    Filter.Tendsto (fun σ : ℝ => σ ^ a * w.P σ) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says that as σ → 0⁺, σ^a·P → 0 for a > 1 and σ^a·P → ∞ for a < 1. That is exactly the two-part `Result`. The listed consequences are correct special cases: a = 2 gives σ²P → 0, and a = 0 gives P → ∞. "Infinitely less often than any 4D world" is just a reading of σ²P → 0. The English claims nothing beyond what `Result` says.
- **From wild: no.** The proof uses the hypothesis, but only by integrating its own definition. The spectral dimension is defined as d_S = −2·d log P / d log σ. If d_S → 2, then the log-derivative of P tends to −1. A standard calculus fact (mean-value / L'Hôpital, the usual "regular variation index" argument) then gives log P / log σ → −1. Read the other way, that is exactly σ^a·P → 0 or ∞ around a = 1. So `Result` is a restatement of the hypothesis in integrated form, P ~ σ^(−d_S/2) up to factors smaller than any power. The physics literature uses that form to *define* d_S. The physics does nothing here. Nothing about two dimensions, the Planck scale, or the shared structure across quantum gravity programs is used. Only the number 2 enters, and it just shifts a threshold: the derivation itself notes that a limit L puts the threshold at L/2. The `needs` example (w2, constant d_S = 4) only shows the hypothesis isn't vacuous. It doesn't add any physics.
- **Novelty: known.** The literature routinely writes the definition d_S = −2 d ln P / d ln σ side by side with P ∝ σ^(−d_S/2) and K(x,x;s) ~ (4πs)^(−d_S/2) (Carlip 0909.3329; Eichhorn–Mizera 1311.2530; causal-set and CDT papers). The fact that a log-derivative limit fixes the power up to sub-power corrections is textbook (Karamata / regular variation).
- **Verdict:** not worth keeping. It's a correct, Lean-checked bit of calculus that unpacks the definition of the spectral dimension. It isn't a consequence of the wild claim.

Searches: one, "spectral dimension return probability P(σ) ~ σ^{-d_s/2} dimensional reduction two short distance heat kernel".

Sources:
- [Carlip, Spontaneous Dimensional Reduction in Short-Distance Quantum Gravity? (0909.3329)](https://arxiv.org/pdf/0909.3329)
- [Spectral Dimension from Nonlocal Dynamics on Causal Sets (1507.00330)](https://arxiv.org/pdf/1507.00330)
- [Towards the map of quantum gravity (1708.07445)](https://arxiv.org/pdf/1708.07445)
- [Ultraviolet dimensional reduction of spacetime with zero-point length (2112.01429)](https://arxiv.org/pdf/2112.01429)
- [Quantum spectral dimension in quantum field theory (1408.0199)](https://ar5iv.arxiv.org/html/1408.0199)
- [Black Hole Remnants from Dynamical Dimensional Reduction? (2111.05018)](https://arxiv.org/pdf/2111.05018)
