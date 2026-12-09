# A metastable Higgs vacuum means the effective potential cannot be convex

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [052-a-metastable-higgs-vacuum-means-the-effective-potential-cann-try3.lean](052-a-metastable-higgs-vacuum-means-the-effective-potential-cann-try3.lean)

## Result
If the electroweak vacuum is metastable in the sense of the hypothesis, then the Standard Model effective Higgs potential `V` is not a convex function of the field.

In quantum field theory, the exact effective potential obtained by Legendre transform is always convex. So this result says something concrete: the potential behind the vacuum-decay claim cannot be that exact potential. It has to be the non-convex, perturbative RG-improved potential, which has a barrier separating our vacuum from a lower state.

## How it follows from the hypothesis
1. From the hypothesis, take a field value `φ` with `V φ < V v`: a lower-energy state exists. By the world's modelling assumption, `v` is a local minimum of `V`.
2. Suppose, for contradiction, that `V` is convex on all of ℝ.
3. Follow the straight line `t ↦ v + t(φ - v)`. It is continuous, so as `t → 0⁺` it tends to `v`. Since `v` is a local minimum, `V v ≤ V(v + t(φ - v))` for all small enough `t > 0`.
4. Pick one such `t` with `0 < t < 1`. Such a `t` exists because the right-neighbourhood filter at 0 is nontrivial.
5. Apply convexity with weights `1 - t` and `t`: `V(v + t(φ - v)) ≤ (1 - t) V v + t V φ`.
6. Because `t > 0` and `V φ < V v`, the right-hand side is strictly less than `V v`. This contradicts step 3, so `V` is not convex.

## Why the hypothesis is needed
The general `World` structure only says that `v` is a local minimum. Take the world with `V φ = (φ - 1)²`, `v = 1` and `Γ = 0`. It satisfies every field of the structure, and its potential is convex: for weights `a + b = 1`, the gap in the convexity inequality is exactly `ab(x - y)² ≥ 0`. So the Result fails there. Non-convexity comes only from the hypothesis's claim that a lower-energy state exists.

```lean
/-- The effective Higgs potential of the world is not a convex function of the field value. -/
def Result (w : World) : Prop := ¬ ConvexOn ℝ Set.univ w.V
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The verdict is to discard it.

**Match.** The Lean `Result` is `¬ ConvexOn ℝ Set.univ w.V`, and the English says that if the hypothesis holds, V is not convex. That matches. The paragraph about the "exact" Legendre-transform potential being convex, and about a barrier, is commentary that Result doesn't formalise. It doesn't change what is claimed.

**From the wild part.** The proof uses only one piece of the hypothesis: `∃ φ, V φ < V v`. The other pieces (Γ > 0, the wall speed tending to 1, τ ≈ 10^139 yr) play no role. The step that does the work is a textbook fact: for a convex function, any local minimum is a global minimum. `v` is a local minimum by a modelling assumption (`v_localMin`). So the Result is just that fact applied to "some point lies below a local minimum", and you get it for any function with that shape. "There is a lower state" means the same thing as "the local minimum is not global", which says the same as "not convex" given that standard lemma. So this is close to a restatement. Nothing about tunnelling, the decay rate, the lifetime or the Standard Model inputs (top mass, strong coupling) is involved.

**Novelty.** Two separate things are already well known. First, a convex function's local minimum is global, which is basic convex analysis. Second, the exact effective potential is convex while the perturbative or RG-improved one is not, and the metastability analyses are done with the non-convex one. This has been discussed since the 1970s–80s (Symanzik; Fujimoto, O'Raifeartaigh and Parravicini) and was revisited in the sources below. One standard-mode search: "effective potential convexity metastable vacuum perturbative non-convex Legendre transform".
- https://arxiv.org/abs/1510.07613 (Convexity, gauge-dependence and tunneling rates)
- https://arxiv.org/abs/hep-ph/0702295 (The Effective Potential, the RG and Vacuum Stability)
- https://arxiv.org/abs/1603.01540 (convexity and degenerate vacua)
- https://arxiv.org/abs/hep-ph/9902264 (convex effective potential for Higgs)
- https://arxiv.org/abs/1507.02498 (non-perturbative fluctuations and metastability)
