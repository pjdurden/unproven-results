# A two-dimensional short-distance limit makes the return probability scale exactly as 1/σ

- Hypothesis: #16 Spacetime becomes two-dimensional at short distance ([file](../../hypotheses/016-spacetime-becomes-two-dimensional-at-short-distance.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [016-a-two-dimensional-short-distance-limit-makes-the-return-prob-try3.lean](016-a-two-dimensional-short-distance-limit-makes-the-return-prob-try3.lean)

## Result
Take any fixed factor k > 0. At short distances the ratio P(kσ)/P(σ) tends to exactly 1/k as σ → 0⁺. In words, doubling the diffusion time halves the return probability, and multiplying it by any factor k divides the return probability by k, in the limit. So the quantity σ·P(σ) stops running near the Planck scale, even though no derivative is involved. The statement compares the walker at two separate scales. That is the kind of data a lattice measurement gives, since such measurements sample P at discrete diffusion times and do not measure the slope d log P/d log σ.

The exponent −1 is the exact value 2 divided by −2. If the short-distance limit were some other value L, the same ratio would tend to k^(−L/2) instead. In the classical world w2 it equals 1/k², so the Result fails there.

## How it follows from the hypothesis
1. Define the log-area L(t) = log(t·P(t)). Because P is positive and differentiable for t > 0, L is differentiable with derivative (P + tP′)/(tP) (`logArea_hasDerivAt`).
2. This derivative is exactly (2 − d_S(t))/(2t) (`logArea_deriv_eq`). The constant 2 enters here: the derivative vanishes when d_S = 2, and only then.
3. Fix k > 0. Write m = min(1,k), M = max(1,k) and A = |k − 1|. Given ε > 0, choose e > 0 with e(A+1) = εm. The Hypothesis gives δ > 0 such that |d_S(t) − 2| < e whenever 0 < t < δ.
4. Take 0 < σ < δ/M. Every t between σ and kσ then satisfies mσ ≤ t < δ, so |L′(t)| ≤ e/(2mσ).
5. The mean value inequality on the segment [σ, kσ] gives |L(kσ) − L(σ)| ≤ e/(2mσ)·Aσ = eA/(2m). This is less than ε because eA = εm − e < 2εm. So L(kσ) − L(σ) → 0 as σ → 0⁺.
6. Apply the exponential: kσP(kσ)/(σP(σ)) → 1. Multiplying by k⁻¹ gives P(kσ)/P(σ) → 1/k.

## Why the hypothesis is needed
The classical world w2 has P = 1/σ² and d_S ≡ 4. It satisfies every axiom of `World`, including the four-dimensional infrared limit. In it, P(2σ)/P(σ) = 1/4 for every σ > 0, so the ratio tends to 1/4 rather than 1/2, and Result fails (`needs`). Only the short-distance value 2 forces the scaling exponent −1. The infrared assumption plays no role in the proof.

```lean
/-- At short distances the return probability scales exactly like `1/σ`:
for every fixed rescaling factor `k > 0`, `P(kσ)/P(σ) → 1/k` as `σ → 0⁺`. -/
def Result (w : World) : Prop :=
  ∀ k : ℝ, 0 < k →
    Filter.Tendsto (fun σ => w.P (k * σ) / w.P σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds k⁻¹)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The English claims more than Result says.
- Result only says that P is *regularly varying* with index −1 as σ → 0⁺, meaning P(kσ)/P(σ) → 1/k for each fixed k. That permits P(σ) = ℓ(σ)/σ where ℓ is any slowly varying factor, for example log(1/σ).
- The title says P "scales exactly as 1/σ". That is false in general.
- The text also says "the quantity σ·P(σ) stops running near the Planck scale". That is also false: σP(σ) can grow without bound like log(1/σ). Only the *ratio* σP(σ) / (kσ·P(kσ)) tends to 1.
- The lattice-measurement remark is commentary. Result does not support it, since lattice data gives P at finitely many σ, not a limit.

**FROM_WILD.** The Result does not come from the wild part of the hypothesis. It is the integrated (finite-ratio) form of the definition of spectral dimension:
- d_S = −2 d log P / d log σ → L implies P(kσ)/P(σ) → k^(−L/2). The write-up says this itself.
- This is a standard real-analysis fact. If the logarithmic derivative of a function converges, the function is regularly varying with that index; this is the smooth-variation part of Karamata theory (Bingham, Goldie and Teugels, *Regular Variation*). The proof is a single application of the mean value inequality.
- No physics enters. "2" is just a parameter value, and the Result is a strictly weaker restatement of the hypothesis: the converse fails, because ratio convergence does not imply the derivative converges. The `needs` example (w2, the 4-dimensional world) only shows that a different limit gives a different exponent, which is trivial.
- The infrared axiom is unused, as the write-up admits.

**NOVELTY.** The relation P(σ) ~ σ^(−d_S/2) and its reading up to slowly varying corrections via Tauberian arguments are standard in the spectral-dimension literature. Durhuus, Jonsson and Wheater's graph-model paper explicitly discusses slowly varying factors and defines lim ψ(λx)/ψ(x) = 1. The CDT papers use P = σ^(−d/2) as the defining scaling. I found no source that states this exact ratio lemma, but it is textbook regular-variation theory.

**Verdict:** not worth keeping. It is a definitional consequence presented as a physics result, and the English description overclaims.

Sources:
- [Spectral dimension in graph models of causal quantum gravity (arXiv:1310.8109)](https://arxiv.org/pdf/1310.8109)
- [Scaling analyses of the spectral dimension in 3D CDT (arXiv:1711.02685)](https://arxiv.org/pdf/1711.02685)
- [Spectral dimension controls decay of quantum first detection probability (arXiv:1802.05504)](https://arxiv.org/pdf/1802.05504)
- [Spectral dimensions from the spectral action (arXiv:1410.7999)](https://arxiv.org/pdf/1410.7999)
- [A second look at transition amplitudes in (2+1)D CDT (arXiv:1610.02408)](https://arxiv.org/pdf/1610.02408)
