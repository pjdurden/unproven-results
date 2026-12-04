# A two-dimensional UV makes the return probability scale exactly as 1/λ under any fixed rescaling near the Planck scale

- Hypothesis: #16 Spacetime becomes two-dimensional at short distance ([file](../../hypotheses/016-spacetime-becomes-two-dimensional-at-short-distance.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [016-a-two-dimensional-uv-makes-the-return-probability-scale-exac-try3.lean](016-a-two-dimensional-uv-makes-the-return-probability-scale-exac-try3.lean)

## Result
Take any spacetime whose spectral dimension tends to 2 as the diffusion time tends to 0. Then for every fixed rescaling factor λ > 0,

  P(λσ) / P(σ) → 1/λ  as σ → 0⁺.

The hypothesis is about an infinitesimal quantity: the log-derivative of P at each scale. The Result is about finite changes of scale. For example, doubling a Planck-scale diffusion time halves the return probability in the limit, whatever shape P has. In analysis terms, P is regularly varying at 0 with index exactly -1. This is the scaling law of flat two-dimensional diffusion, P ∝ σ^(-1). It holds even though P need not be a power law at any scale, and its prefactor may drift slowly.

## How it follows from the hypothesis
1. **Cauchy mean value step (`logP_mvt`).** Apply Cauchy's mean value theorem to log P and log on [a, b] with 0 < a < b. This gives a point c in (a, b) where log P(b) − log P(a) = −(d_S(c)/2)·(log b − log a). The derivative of log P is P'/P. Multiplying it by c gives −d_S(c)/2.
2. **Error bound (`logP_bound_lt`, `logP_bound`).** Suppose |d_S − 2| < ε on (0, δ). Then for any a, b in (0, δ),
   |log P(b) − log P(a) + (log b − log a)| ≤ ε·|log b − log a|.
   This holds in either order of a and b, because the error term equals −((d_S(c) − 2)/2)·(log b − log a).
3. **Log-ratio limit (`log_ratio_tendsto`).** Take b = λσ and a = σ, so that log b − log a = log λ. Given ε, apply the hypothesis with tolerance ε/(|log λ| + 1). Then take σ < δ₀/(λ + 1), so that both σ and λσ lie in (0, δ₀). The error is then below ε. So log P(λσ) − log P(σ) → −log λ.
4. **Exponentiate (`main`).** Since P is positive, exp(log P(λσ) − log P(σ)) = P(λσ)/P(σ). Also exp(−log λ) = 1/λ. Continuity of exp finishes the proof.

## Why the hypothesis is needed
The world w2 has P = 1/σ², so it is four-dimensional at every scale. It satisfies every axiom of `World`. But P(2σ)/P(σ) = 1/4 for every σ, not 1/2, so the Result fails there (`needs`). The same argument shows that a UV limit d_S → d* forces the ratio to tend to λ^(-d*/2). The exponent −1 appears only when the short-distance dimension is exactly 2, so the Result depends on the specific claim of the hypothesis. The converse is not claimed. Regular variation of index −1 does not force d_S itself to converge, because the log-derivative can oscillate.

```lean
/-- Near the Planck scale the return probability scales exactly like flat
two-dimensional diffusion under every finite rescaling `λ` of diffusion time:
`P(λσ)/P(σ) → 1/λ` as `σ → 0⁺`. -/
def Result (w : World) : Prop :=
  ∀ l : ℝ, 0 < l →
    Filter.Tendsto (fun σ => w.P (l * σ) / w.P σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds l⁻¹)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The body of the English text matches `Result`: for each fixed λ > 0, P(λσ)/P(σ) → 1/λ as σ → 0⁺, which is regular variation at 0 with index −1. The body says correctly that this is a limit and that P need not be a power law. Two small problems:
  - The headline says P scales "exactly as 1/λ." That suggests exact scaling, but the formal statement only holds in the limit σ → 0⁺.
  - The "Why the hypothesis is needed" section says the ratio tends to λ^(−d*/2) for a general UV limit d*. Lean does not prove this; it proves only the d* = 2 case and the w2 counterexample.

  Neither problem misstates what `Result` says, so I answered YES.
- **FROM_WILD.** The hypothesis is genuinely needed, and w2 shows `Result` does not follow from the `World` axioms alone. But the step from the hypothesis to `Result` is standard regular-variation theory. The hypothesis says σP′(σ)/P(σ) → −1. That is the von Mises / "smooth variation" condition, and it implies that P is regularly varying with index −1. You get this by integrating the log-derivative, which is the Karamata representation (Bingham–Goldie–Teugels, *Regular Variation*, 1987). The four proof steps (mean value theorem, error bound, log-ratio limit, exponentiate) rebuild that textbook lemma.

  `Result` is also a weaker restatement of the hypothesis in finite-ratio form. In physics terms, saying "spectral dimension 2 in the UV" already means "P ~ σ^(−1) up to slowly varying corrections." The physics content (d_S → 2) goes in as an assumption and comes out in different words. Nothing new about Carlip's dimensional-reduction claim is learned.
- **NOVELTY.** I ran one web search: "regular variation limit x f'(x)/f(x) → ρ implies f regularly varying index ρ Karamata representation." It didn't find a source that states this exact implication in one line. The closest match is the hazard-rate paper below, which proves the same statement for survival functions (t·h(t) → α implies regular variation with index −α). The other results cover the definition and the Karamata representation, and the implication follows from that representation. The physics reading is also standard: in the causal dynamical triangulations (CDT) and asymptotic-safety literature, d_S is defined so that P(σ) ~ σ^(−d_S/2) (Carlip, arXiv:1705.05417). So the result is known, just written for σ → 0⁺ instead of x → ∞.
- **Verdict:** Not worth keeping. It is a correct but routine translation of the hypothesis into regular-variation language, using known mathematics.

Sources:
- [Toward a Hazard Rate Framework for Regular and Rapid Variation (arXiv 2504.11655)](https://arxiv.org/html/2504.11655v1)
- [Slowly varying function – Wikipedia](https://en.wikipedia.org/wiki/Slowly_varying_function)
- [RegVar notes (Kevei, Szeged)](https://www.math.u-szeged.hu/~kevei/tanitas/1819regvar/RegVar_notes.pdf)
- [Carlip, arXiv:1705.05417](https://arxiv.org/abs/1705.05417)
