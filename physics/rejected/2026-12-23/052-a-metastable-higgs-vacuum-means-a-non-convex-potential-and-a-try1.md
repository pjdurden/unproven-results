# A metastable Higgs vacuum means a non-convex potential and a decay probability below 10^-500

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [052-a-metastable-higgs-vacuum-means-a-non-convex-potential-and-a-try1.lean](052-a-metastable-higgs-vacuum-means-a-non-convex-potential-and-a-try1.lean)

## Result
Take any world where the electroweak vacuum is metastable as the hypothesis describes. Then three things hold:

1. The Higgs effective potential `V` is not convex on the real line.
2. The expected number of bubble nucleations in a four-volume of (2×10^10 years)^4 is strictly positive. That four-volume is larger than our past light cone, whose age is about 1.4×10^10 years.
3. That same expected number is at most 10^-500.

So the potential must have a barrier somewhere, and the universe is certainly doomed. Yet the chance that it should already have decayed is below 10^-500.

## How it follows from the hypothesis
1. The hypothesis gives a field value φ with V(φ) < V(v). The model also assumes v is a local minimum.
2. Suppose V were convex. Pick t in (0, 1] small enough that the point (1-t)v + tφ lies in the neighbourhood where v is a minimum. Convexity gives V((1-t)v + tφ) ≤ (1-t)V(v) + tV(φ), which is strictly less than V(v). The local-minimum property gives V(v) ≤ V((1-t)v + tφ). These two statements contradict each other, so V is not convex. This step is the lemma `not_convex_of_local_not_global`.
3. Positivity follows from Γ > 0.
4. From Γτ⁴ = 1 and τ ≥ 10^138 we get τ⁴ ≥ (10^138)^4. Since Γ ≥ 0, Γ·(10^138)^4 ≤ Γτ⁴ = 1.
5. For any x ≥ 1 with 16 ≤ x^12, we have (2x^10)^4·x^500 = 16·x^540 ≤ x^12·x^540 = (x^138)^4 (lemma `key`). Setting x = 10 and combining with step 4 gives Γ·(2×10^10)^4·10^500 ≤ 1.

## Why the hypothesis is needed
Some worlds satisfy every modelling axiom but have Γ = 0. In such a world the expected number of bubbles is exactly 0, so the positivity clause of the result fails. The non-convexity clause depends on there being a lower state. The upper bound on Γ comes entirely from the lifetime window around 10^139 years.

```lean
/-- The SM Higgs potential is non-convex, and the expected number of vacuum bubbles in a
four-volume `(2·10^10 yr)^4` (larger than our past light cone) is positive yet at most `10^-500`. -/
def Result (w : World) : Prop :=
  ¬ ConvexOn ℝ Set.univ w.V ∧
  0 < w.Γ * ((2 : ℝ) * 10 ^ 10) ^ 4 ∧
  w.Γ * ((2 : ℝ) * 10 ^ 10) ^ 4 * (10 : ℝ) ^ 500 ≤ 1
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English goes further than `Result`. "The universe is certainly doomed" and "the potential must have a barrier" are physics readings that `Result` doesn't state. `Result` only says ¬ConvexOn, Γ·V₄ > 0, and Γ·V₄·10^500 ≤ 1. Γ > 0 in a toy `World` doesn't mean decay is certain in any formal sense: the model has no dynamics, no probability, and no future. Calling Γ·V₄ "the chance it should already have decayed" also adds a probability reading that the formal statement doesn't contain. So the English claims more than `Result`.
- **FROM_WILD:** NO. Each clause of `Result` is trivial or just restates part of the hypothesis:
  - **(1) Non-convexity** is standard math: a convex function with a local minimum has that point as a global minimum. It uses only the local-min axiom and the existence of some lower point φ. It doesn't depend on the physics of metastability, tunnelling, or the 10^139 number.
  - **(2) Positivity** is Γ > 0 multiplied by a positive constant. That just restates a hypothesis clause.
  - **(3) The upper bound** is arithmetic on the hypothesis's own number. τ ≥ 10^138 gives Γ ≤ 10^-552, and multiplying by (2·10^10)^4 ≈ 1.6·10^41 gives about 10^-511. The 10^-500 bound is that same number made weaker. Nothing in the bound comes from the claim that the vacuum is false. Any world where Γ happens to fall in that range gives the same bound.
  - The wall-speed clause of the hypothesis is never used.
- **NOVELTY:** KNOWN. Andreassen–Frost–Schwartz (arXiv:1707.08124) report a lifetime of 10^139 years, and more than 10^58 years at 95% confidence. My search didn't turn up a quoted light-cone probability figure. Still, the claim that the chance of decay inside our past light cone is negligible follows directly from that lifetime, and turning a lifetime into an expected bubble count in a four-volume is textbook (Coleman–Callan; Γ·τ⁴ = 1 is how the paper defines lifetime). Nothing here is new.
- **Verdict:** Not worth keeping. It's a dimensional rewrite of the input number plus a lemma about convex functions.

Sources:
- [arXiv:1707.08124 abstract](https://arxiv.org/abs/1707.08124v2)
- [ar5iv full text](https://ar5iv.arxiv.org/html/1707.08124)
- [Harvard HETG news: The Complete Lifetime of the Standard Model](https://hetg.physics.harvard.edu/news/complete-lifetime-standard-model)
