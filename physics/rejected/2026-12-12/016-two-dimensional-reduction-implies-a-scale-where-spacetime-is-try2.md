# Two-dimensional reduction implies a scale where spacetime is exactly 3-dimensional (and exactly d-dimensional for every d between 2 and 4)

- Hypothesis: #16 Spacetime becomes two-dimensional at short distance ([file](../../hypotheses/016-spacetime-becomes-two-dimensional-at-short-distance.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [016-two-dimensional-reduction-implies-a-scale-where-spacetime-is-try2.lean](016-two-dimensional-reduction-implies-a-scale-where-spacetime-is-try2.lean)

## Result
Suppose the spectral dimension falls to 2 at short distances and goes to 4 at long distances. Then for every real number d with 2 < d < 4 there is a diffusion scale σ > 0 where the spectral dimension equals d exactly. In particular, at some finite scale a random walker sees spacetime as exactly three-dimensional.

This needs no continuity of d_S. The model assumes only that P is differentiable, so P' and d_S may be discontinuous. A discontinuous function can jump straight from below 3 to above 3. The spectral dimension cannot, because it is a derivative in disguise: d_S(e^t) = d/dt[-2 log P(e^t)]. Darboux's theorem says every derivative has the intermediate value property, even when it is not continuous.

## How it follows from the hypothesis
1. Fix d with 2 < d < 4. The hypothesis gives d_S → 2 < d as σ → 0⁺. So there is a scale a > 0 with d_S(a) < d.
2. The long-distance assumption gives d_S → 4 > d as σ → ∞. So there is a scale b > a with d_S(b) > d.
3. In log time t = log σ, set F(t) = -2 log P(e^t). This is well defined because P > 0. The chain rule gives F'(t) = -2 e^t P'(e^t)/P(e^t) = d_S(e^t) for every t.
4. On [log a, log b] we have F'(log a) = d_S(a) < d < d_S(b) = F'(log b). By Darboux's theorem (Mathlib's `exists_hasDerivWithinAt_eq_of_gt_of_lt`), some t in that interval has F'(t) = d.
5. Then σ = e^t > 0 satisfies d_S(σ) = d.

## Why the hypothesis is needed
The world `w2` (P = 1/σ²) satisfies every assumption in `World` but has d_S ≡ 4 at every scale. So it never takes the value 3, and the Result fails. The long-distance limit alone does not force any scale to be 3-dimensional. The short-distance value 2 is what makes the dimension pass through every value in between.

```lean
/-- Every intermediate dimension between 2 and 4 is realised exactly at some diffusion scale. -/
def Result (w : World) : Prop :=
  ∀ d : ℝ, 2 < d → d < 4 → ∃ σ : ℝ, 0 < σ ∧ specDim w σ = d
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says that for every d in (2, 4) there is some σ > 0 where d_S(σ) = d exactly, and that d = 3 is one case. That is exactly what `Result` states, and it claims nothing more. The point that d_S need not be continuous is a correct remark about the proof (Darboux's theorem applied to F(t) = −2 log P(eᵗ)). It does not widen the claim.
- **From the wild part: no.** The result is the intermediate value property applied to the hypothesis's endpoint. It is not a consequence of the physics in it.
  - The proof uses the hypothesis only to find one scale a where d_S(a) < d.
  - The value 2 is never used as a value. Any short-distance limit below d would give the same conclusion for d. Even a limit inferior below d would do, and so would one scale anywhere with d_S < d. That is far weaker than "spacetime is 2D at the Planck scale".
  - The physics claims that the bottom is one space and one time dimension, and that several quantum gravity programs share one structure. Neither plays any role.
  - The `w2` counterexample only shows that you need some low value somewhere. It does not show the result depends on the content of the hypothesis.
  - Everything else is standard analysis (Darboux / the intermediate value theorem) plus the `ir_four` modelling assumption. In physics terms the claim is a tautology: a quantity that flows from 2 to 4 takes the value 3 somewhere.
  - The Darboux argument is a nice touch, but it only removes a continuity assumption that no physical model in this literature breaks. Every computed d_S(σ) is smooth.
- **Novelty: known.** The literature has said since 2005 that the spectral dimension flows smoothly and continuously from about 4 in the infrared to about 2 in the ultraviolet. In causal dynamical triangulations (CDT) it is fitted by a monotone formula, so it passes through every value in between, including 3, by construction.
  - Ambjørn, Jurkiewicz & Loll, "Spectral Dimension of the Universe" (hep-th/0505113): d_S = 4 at large scales, falling at short scales.
  - Coumbe & Jurkiewicz (JHEP 2015, arXiv:1411.7712) say the dimension "smoothly decreases" from about 4 to about 3/2. This also shows the endpoint 2 is not settled, which further weakens the idea that anything here depends on the value 2.
  - Carlip's review "The Small Scale Structure of Spacetime" (arXiv:1009.1136) and arXiv:1705.05417 describe the same continuous running.
  - My single search did not turn up the exact fit d_S(σ) = a − b/(σ+c). It doesn't matter: the smooth flow through intermediate values is established either way.
- **Verdict:** not worth keeping. It is a trivial corollary of the intermediate value theorem, and the hypothesis is used only to supply one scale with a low value.

Sources:
- [Ambjørn, Jurkiewicz, Loll – Spectral Dimension of the Universe (hep-th/0505113)](https://arxiv.org/pdf/hep-th/0505113)
- [ar5iv version of hep-th/0505113](https://ar5iv.labs.arxiv.org/html/hep-th/0505113)
- [Coumbe & Jurkiewicz – Evidence for Asymptotic Safety from Dimensional Reduction in CDT (1411.7712)](https://ar5iv.labs.arxiv.org/html/1411.7712)
- [JHEP03(2015)151](https://link.springer.com/article/10.1007/JHEP03(2015)151)
- [Carlip – The Small Scale Structure of Spacetime (1009.1136)](https://arxiv.org/pdf/1009.1136)
- [CDT review (2604.05641)](https://arxiv.org/pdf/2604.05641)
- [arXiv:1711.02685](https://web3.arxiv.org/pdf/1711.02685)
