# Two-dimensional diffusion at short distances makes the coincident-point propagator diverge more slowly than any power of the cutoff

- Hypothesis: #16 Spacetime becomes two-dimensional at short distance ([file](../../hypotheses/016-spacetime-becomes-two-dimensional-at-short-distance.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [016-two-dimensional-diffusion-at-short-distances-makes-the-coinc-try3.lean](016-two-dimensional-diffusion-at-short-distances-makes-the-coinc-try3.lean)

## Result

Define G(ε) = ∫_ε^1 P(σ) dσ. In heat-kernel form, this is the coincident-point Green's function (the propagator at zero separation), cut off at short distances at diffusion time ε. It is the basic ultraviolet divergence of a quantum field living on the spacetime.

If the spectral dimension flows to 2 at short distances, then for every δ > 0

  ε^δ · G(ε) → 0 as ε → 0⁺.

So the ultraviolet divergence is weaker than any power of the cutoff, which is the 2-dimensional (at most logarithmic) behaviour. In a world that stays 4-dimensional, G(ε) = 1/ε − 1, which diverges quadratically in length.

## How it follows from the hypothesis

1. `exists_delta`: d_S(σ) → 2 means that for each η > 0 there is a scale δ with 2 − η < d_S(σ) < 2 + η on (0, δ).
2. `deriv_g`, `logderiv_id`: g(σ) = a·log σ + log P(σ) is differentiable, and σ·g'(σ) = a − d_S(σ)/2. This is the only place where d_S enters.
3. `tendsto_atBot_of_logderiv`: if σ·g'(σ) ≥ c > 0 on (0, δ), then g − c·log σ is monotone there (by the mean value theorem). Hence g(σ) ≤ const + c·log σ → −∞.
4. `uv_power`: take a = 1 + η and c = η/2. Step 1 gives a − d_S/2 > η/2, so step 3 applies. Together with `rpow_mul_P` this gives σ^(1+η)·P(σ) = exp g(σ) → 0. This is where the exact value 2 is used: the return probability grows no faster than σ^(−1−η).
5. `main`: by step 4 there is a scale r₀ < 1 with P(σ) ≤ σ^(−(1+δ/2)) on (0, r₀]. Split G(ε) = ∫_ε^{r₀} P + K. Comparing with ∫_ε^{r₀} σ^(−1−δ/2) dσ ≤ ε^(−δ/2)/(δ/2) gives 0 ≤ ε^δ·G(ε) ≤ ε^(δ/2)/(δ/2) + K·ε^δ. The squeeze theorem finishes the proof, with positivity of P giving the lower bound.

## Why the hypothesis is needed

The world `w2` (P = 1/σ², d_S ≡ 4) satisfies every axiom of `World`. In it, G(ε) = 1/ε − 1 (lemma `w2_prop`, by the fundamental theorem of calculus). So ε·G(ε) → 1 ≠ 0, and `Result` fails at δ = 1.

More generally, any ultraviolet limit d > 2 gives P ~ σ^(−d/2) and a power divergence ε^(1−d/2), so `Result` fails for small δ. Two is exactly the threshold where the coincident-point divergence stops being a power law. The infrared axiom alone cannot give this.

```lean
open Filter Set

/-- Coincident-point propagator with ultraviolet cutoff `ε` (in diffusion time):
`G(ε) = ∫_ε^1 P(σ) dσ`, the heat-kernel form of the Green's function at zero separation. -/
def coincidentProp (w : World) (ε : ℝ) : ℝ := intervalIntegral w.P ε 1 MeasureTheory.volume

/-- The ultraviolet divergence of the coincident-point propagator is weaker than every
power of the cutoff: `ε^δ G(ε) → 0` as `ε → 0⁺` for every `δ > 0`. -/
def Result (w : World) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    Tendsto (fun ε : ℝ => ε ^ δ * coincidentProp w ε) (nhdsWithin 0 (Ioi 0)) (nhds 0)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **Match.** The headline claim matches `Result`: "diverges more slowly than any power of the cutoff" is exactly ∀δ>0, ε^δ·G(ε)→0. The body goes further. It calls the result "the 2-dimensional (at most logarithmic) behaviour", and `Result` does not prove that. d_S→2 only gives P(σ)=σ^(−1+o(1)). That still allows, for example, P∝σ⁻¹·log²(1/σ), whose G(ε)∼log³(1/ε) is worse than logarithmic. The "at most logarithmic" wording claims more than was proved, so as a hostile referee I answer NO. Removing the parenthetical would make it YES. A smaller point: the proof only uses the upper bound (limsup d_S ≤ 2), not the full limit, so "two is the threshold" is fair but the hypothesis is used in a weaker form than stated.
- **From the wild part.** The result really does depend on the hypothesis. The `World` axioms (positivity, differentiability, d_S→4 at long distances) don't give it, and w2 (P=1/σ², G=1/ε−1) is a valid counterexample. The exact value 2 is what matters, not just "some reduction", and the hypothesis is not instantiated trivially. Still, it is close to a restatement. Spectral dimension is defined as the log-slope of P, and the result is the integrated version of that slope: P≲σ^(−1−η) gives ∫P≲ε^(−η). This is a standard calculus step, not physics.
- **Novelty.** This is known. It is the usual power-counting motivation in the dimensional-reduction literature. Carlip, "Spontaneous Dimensional Reduction in Short-Distance Quantum Gravity?" (arXiv:0909.3329), Laplace-transforms the heat kernel into the propagator. He notes that a two-dimensional return probability gives a logarithmic short-distance propagator, the signature of a 2D field theory, and ties this to the asymptotic-safety fixed point with anomalous dimension 2−d. The Lean version adds rigour (a Tauberian-style log-derivative argument and a squeeze), but no new physics. The literature already states the stronger log form heuristically.
- **Verdict.** This is a correct, honestly non-trivial formalization of a textbook consequence, and it is not new. It isn't worth keeping as a novel result. It could be kept as a sanity-check lemma if the "at most logarithmic" wording is removed.
- **Search:** "Carlip spectral dimension two short distance Green's function logarithmic divergence renormalizability heat kernel return probability".

Sources:
- [Carlip, arXiv:0909.3329](https://arxiv.org/pdf/0909.3329)
- [Carlip, escholarship version](https://escholarship.org/content/qt02s7k3pf/qt02s7k3pf.pdf?t=om50ta)
- [Dimensional reduction in causal set gravity, arXiv:1506.08775](https://arxiv.org/pdf/1506.08775)
