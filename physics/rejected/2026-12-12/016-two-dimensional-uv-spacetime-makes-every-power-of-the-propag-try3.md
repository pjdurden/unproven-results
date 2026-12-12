# Two-dimensional UV spacetime makes every power of the propagator beyond the first UV-finite

- Hypothesis: #16 Spacetime becomes two-dimensional at short distance ([file](../../hypotheses/016-spacetime-becomes-two-dimensional-at-short-distance.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [016-two-dimensional-uv-spacetime-makes-every-power-of-the-propag-try3.lean](016-two-dimensional-uv-spacetime-makes-every-power-of-the-propag-try3.lean)

## Result

Suppose the return probability P satisfies the hypothesis, so d_S(σ) → 2 as σ → 0⁺. Then for every exponent a > 0 the integral

  ∫₀¹ σ^a P(σ) dσ

converges. Add a mass to cut off large σ. Then ∫₀^∞ σ^a P(σ) e^{-m²σ} dσ = Γ(1+a) · Tr (Δ + m²)^{-(1+a)}. So the result says that every power (Δ + m²)^{-s} with s > 1 has a UV-finite trace (its coincident-point value), and this includes fractional powers. For s = 2 (a = 1) this quantity is the zero-momentum one-loop bubble of a quartic scalar coupling. On a spacetime that stays four-dimensional, ∫₀¹ σ P dσ = ∫₀¹ σ⁻¹ dσ diverges. This is the familiar logarithmic divergence of the 4D φ⁴ coupling.

The threshold a > 0 is where the value 2 matters. If d_S tended to some other value d_UV, the integrand would behave like σ^{a − d_UV/2}. Convergence for every a > 0 then needs d_UV ≤ 2. A spacetime that reduces only to three dimensions would still give a divergent integral for every a ≤ 1/2. So some dimensional reduction is not enough. Reduction all the way to 2 is what makes all of these traces finite.

## How it follows from the hypothesis

1. Take ε = a. By the hypothesis there is δ > 0 such that d_S(σ) < 2 + a for all 0 < σ < δ.
2. Write d_S = −2σP′/P and use P > 0. This gives (1 + a/2) P(σ) + σ P′(σ) > 0 on (0, δ).
3. Let g(σ) = σ^{1+a/2} P(σ). Its derivative is (σ^{1+a/2}/σ) · ((1 + a/2)P + σP′), which is positive on (0, δ). So g is monotone there (`monotoneOn_of_deriv_nonneg`).
4. Put b = min(δ/2, 1) and K = g(b). For 0 < σ ≤ b we have g(σ) ≤ K. Splitting σ^a = σ^{a/2−1} · σ^{1+a/2} then gives σ^a P(σ) ≤ K σ^{a/2 − 1}.
5. The exponent a/2 − 1 is greater than −1, so σ^{a/2−1} is integrable on (0, b]. By domination, σ^a P is integrable on (0, b]. It is measurable because P is differentiable and therefore continuous.
6. On [b, 1], σ^a P is continuous on a compact interval and therefore integrable. Joining (0, b] and (b, 1] gives integrability on (0, 1].

## Why the hypothesis is needed

The world `w2` with P(σ) = σ⁻² is a valid World: it is positive, differentiable and four-dimensional at large σ. Its d_S is identically 4. For a = 1 the integrand σ · σ⁻² = σ⁻¹ is not integrable on (0, 1], because 0 lies in [0, 1] (`intervalIntegrable_inv_iff`). So Result fails there. More generally, Result fails whenever the short-distance dimension stays above 2. The bound in step 4 needs d_S < 2 + a near 0 for every a > 0, and that is exactly the statement that the dimension falls to 2 (or below).

```lean
/-- UV finiteness of all propagator powers beyond the first: for every `a > 0`
the diffusion integral `∫₀¹ σ^a P(σ) dσ` converges. -/
def Result (w : World) : Prop :=
  ∀ a : ℝ, 0 < a →
    MeasureTheory.IntegrableOn (fun σ : ℝ => σ ^ a * w.P σ) (Set.Ioc 0 1)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:

**1. MATCH: NO.** Result only says that for every a > 0, σ^a·P(σ) is integrable on (0, 1]. The English claims several things the Lean does not:
- **The trace claim isn't in the Lean.** The English says ∫₀^∞ σ^a P e^{-m²σ} dσ = Γ(1+a)·Tr(Δ+m²)^{-(1+a)}, so that "every propagator power s > 1 has a UV-finite trace." But `World` never ties P to a Laplacian. P is any positive differentiable function with d_S → 4 at large σ. The large-σ part with the mass e^{-m²σ} is also never formalized.
- **The "only 2 works" claim is unproved.** The English says convergence for every a > 0 needs d_UV ≤ 2, and that reduction all the way to 2 is required. The Lean has no such converse. It only gives one counterexample, w2, where d_S is identically 4. The general statement is probably true, but it is stated, not proved.
- **The physics labels are commentary.** Calling a = 1 the "zero-momentum one-loop bubble of φ⁴" adds meaning that Result does not carry.

**2. FROM_WILD: YES, but shallow.** Result really does use the short-distance (UV) limit, not the modelling assumption `ir_four`. w2 satisfies every World axiom and still fails Result at a = 1, so Result does not follow from the axioms alone. The dependence is elementary, though. d_S → 2 means P(σ) = σ^{-1+o(1)} as σ → 0⁺, and integrability of σ^{a-1-ε} is then just a power-counting step. Result is also strictly weaker than the hypothesis: limsup d_S ≤ 2 near 0 is enough, so d_S → 1 or d_S → 0 would also give it. It isn't a restatement, but it is a power-counting consequence with a thin hypothesis–result relationship.

**3. NOVELTY: KNOWN.** The reason this literature cares about d_S = 2 in the UV is power counting. At 2 the gravitational coupling becomes dimensionless and loop integrals improve. Hořava–Lifshitz gravity with z = 3 gives d_S = 2 together with power-counting renormalizability. Asymptotic safety gives d_S = 2 at the fixed point, where it is linked to the coupling staying finite. An effective 1/p⁴ propagator in 4D gives return probability P ~ σ^{-1}, which is the same statement. Carlip's reviews connect the spectral dimension, the heat-kernel return probability, and UV finiteness or renormalizability. The search did not turn up this exact "all powers s > 1 of the propagator have a finite trace" phrasing. It is a one-line power-counting corollary of known results, not a new result.

**Verdict: not worth keeping.** The math is correct but trivial, the English goes beyond the Lean, and the content is textbook power counting.

Sources:
- [Carlip, arXiv:1705.05417](https://arxiv.org/abs/1705.05417)
- [Carlip 2019 update, arXiv:1904.04379](https://ar5iv.arxiv.org/html/1904.04379)
- [Carlip, Spontaneous Dimensional Reduction?, arXiv:0909.3329](https://arxiv.org/pdf/0909.3329)
- [Dynamical dimensional reduction (Wikipedia)](https://www.wikipedia.org/wiki/Dynamical_dimensional_reduction)
- [arXiv:1009.1136](https://pdf.arxiv.org/pdf/1009.1136)
