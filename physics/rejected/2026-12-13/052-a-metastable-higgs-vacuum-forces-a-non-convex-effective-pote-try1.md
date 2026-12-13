# A metastable Higgs vacuum forces a non-convex effective potential

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [052-a-metastable-higgs-vacuum-forces-a-non-convex-effective-pote-try1.lean](052-a-metastable-higgs-vacuum-forces-a-non-convex-effective-pote-try1.lean)

## Result
If the hypothesis holds, the Standard Model effective potential `V` is not convex on the real line. So the potential has to bend down somewhere between our vacuum and the lower state: there is a real barrier, and no convex model of the Higgs potential can produce the metastability that was claimed.

## How it follows from the hypothesis
1. The hypothesis gives a field value `φ` with `V φ < V v`, so our vacuum is not the lowest state.
2. Suppose `V` were convex on all of ℝ.
3. By the modelling assumption, `v` is a local minimum of `V`. For a convex function on a convex set, every local minimum is a global minimum (Mathlib: `IsMinOn.of_isLocalMin_of_convex_univ`). So `V v ≤ V ψ` for every `ψ`.
4. Taking `ψ = φ` gives `V v ≤ V φ`, which contradicts step 1. So `V` is not convex.

## Why the hypothesis is needed
Every World makes `v` a local minimum, but that alone does not rule out convexity. The world with `V φ = (φ - 1)^2`, `v = 1`, `Γ = 0` and a subluminal wall-speed profile meets every structural axiom. Its potential is convex, so the Result fails there. The non-convexity comes entirely from the claim that there is a lower state.

```lean
/-- The effective potential is not convex on ℝ: there is a potential barrier somewhere. -/
def Result (w : World) : Prop := ¬ ConvexOn ℝ Set.univ w.V
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The formal Result says only `¬ ConvexOn ℝ Set.univ w.V`. The English goes further. It says the potential "has to bend down somewhere between our vacuum and the lower state," which places the non-convexity in a particular region; the Lean statement doesn't. It also calls this "the Standard Model effective potential," but `V` is any real function. In the witness it's a toy quartic, so nothing SM-specific is proven. Saying "there is a real barrier" and "no convex model of the Higgs potential can produce metastability" adds physics meaning to a bare non-convexity statement. The headline claim roughly matches, but the extra claims are more than Lean proves. Since I'm unsure, the answer is NO.
- **FROM_WILD.** The result uses only the first conjunct, `∃ φ, V φ < V v`. Combined with the structural assumption `IsLocalMin V v`, that just says v is a local minimum that isn't global, which is the definition of a false vacuum. Non-convexity then follows from a standard fact: for a convex function, any local minimum is a global minimum (Mathlib `IsMinOn.of_isLocalMin_of_convex_univ`). None of the actual physics content is used: Γ > 0, the wall speed tending to c, and τ ≈ 10^139 yr are all irrelevant. The result restates "metastable" in convex-analysis language, so the wild part of the hypothesis is decorative.
- **NOVELTY.** It's textbook that a false vacuum needs a barrier, and that a convex function has at most one local minimum, which is then global. The literature describes metastable vacua as local minima separated from the true vacuum by a potential barrier through which decay tunnels, e.g. https://arxiv.org/pdf/1710.05334 and https://arxiv.org/pdf/2105.01996. I found no source that states "convex ⇒ no false vacuum" in those exact words, but it's elementary and implicit everywhere.
- **Verdict:** not worth keeping. It's a trivial definitional consequence, and the English oversells it.

Sources:
- [Fate of the true-vacuum bubbles (arXiv:1710.05334)](https://arxiv.org/pdf/1710.05334)
- [arXiv:2105.01996](https://www.arxiv.org/pdf/2105.01996)
- [Rolling Through a Vacuum (arXiv:1304.6954)](https://arxiv.org/pdf/1304.6954)
- [Metastable dark energy (arXiv:1611.00428)](https://arxiv.org/pdf/1611.00428)
