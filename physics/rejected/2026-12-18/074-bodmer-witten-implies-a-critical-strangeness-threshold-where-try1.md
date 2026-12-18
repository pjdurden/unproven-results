# Bodmer–Witten implies a critical strangeness threshold where strange matter is exactly degenerate with iron

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [074-bodmer-witten-implies-a-critical-strangeness-threshold-where-try1.lean](074-bodmer-witten-implies-a-critical-strangeness-threshold-where-try1.lean)

## Result
Assume the Bodmer–Witten hypothesis holds. Then there is a critical strangeness per baryon δ > 0 with two properties:
1. Every neutral bulk quark matter composition with strangeness below δ has a higher energy per baryon than ⁵⁶Fe. This includes all compositions with only a small amount of strangeness added.
2. At exactly strangeness δ, some neutral composition has the same energy per baryon as ⁵⁶Fe.

So bound strange matter cannot be reached gradually from ordinary matter. There is a finite gap in strangeness, and the boundary of the bound region touches the iron energy exactly. Without the hypothesis no such degenerate composition needs to exist.

## How it follows from the hypothesis
1. Let S be the set of neutral compositions (yu, yd, ys, ye) with quarkE ≤ E(⁵⁶Fe). S is closed: each neutrality condition is a closed condition, and quarkE is continuous (`strangeBound_closed`).
2. Neutrality forces every coordinate into [0, 3]. So S is a closed subset of a compact box, and therefore compact (`strangeBound_compact`).
3. The hypothesis gives a neutral ground state strictly below iron, so S is nonempty. A continuous function on a nonempty compact set has a minimum. So the coordinate ys reaches a minimum δ on S at some point (a, b, δ, e).
4. δ > 0. If δ were 0, the point (a, b, 0, e) would be neutral two-flavour matter at or below iron. That contradicts `ud_unstable`.
5. Take a neutral composition with ys < δ. If it were at or below iron it would belong to S, which contradicts the minimality of δ. So it lies strictly above iron.
6. Suppose quarkE(a, b, δ, e) < E(Fe). Mix this point linearly with the neutral ud point (1, 2, 0, 0), using weight t. The mixture stays neutral and has strangeness (1 − t)δ < δ. Continuity of quarkE keeps its energy below iron for some small t > 0. That puts a point of S below δ, which is a contradiction. So the energy at δ is exactly E(Fe).

## Why the hypothesis is needed
Take the world where quarkE is the constant 940 MeV and every nucleus has 930 MeV. It satisfies every field of `World`, but no neutral composition has energy equal to iron's. So the degeneracy clause fails, and `Result` is false there (`needs`). The threshold exists only because the hypothesis puts some strange composition below iron while all two-flavour matter sits above it.

```lean
/-- Critical strangeness: below strangeness `δ` every neutral quark-matter composition is
above iron, and at strangeness exactly `δ` some neutral composition is degenerate with iron. -/
def Result (w : World) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    (∀ yu yd ys ye, Neutral yu yd ys ye → ys < δ → w.nucE 26 56 < w.quarkE yu yd ys ye) ∧
    ∃ yu yd ye, Neutral yu yd δ ye ∧ w.quarkE yu yd δ ye = w.nucE 26 56
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH.** Points 1 and 2 of the English claim say what `Result` says: some δ > 0 exists, every neutral composition with ys < δ is above iron, and some neutral composition at ys = δ is exactly degenerate with iron. The sentence "cannot be reached gradually / finite gap in strangeness" is only a gloss on δ > 0. It is harmless, but it is misleading, because the theorem gives no lower bound on δ. δ could be 10⁻¹⁰. "Without the hypothesis no such composition needs to exist" corresponds to `notAlways`/`needs`. I found no clear overclaim.
- **FROM_WILD.** The answer is NO. The result is generic topology (compactness plus an intermediate-value argument) applied to a continuous function that takes values on both sides of a threshold. `ud_unstable` (a modelling assumption) puts every ys = 0 point strictly above iron. The hypothesis contributes only one fact: a single neutral point lies below iron. The ground-state minimisation clause is never used. Any continuous function on a connected compact domain that goes from above a level to below it gives a "critical boundary" where it equals that level. So the "degenerate composition" is a level-set artifact, not physics.
- **The physics is weak as well.** In a real system the composition (yu, yd, ys, ye) is fixed by β-equilibrium at a given density. It is not a free coordinate. An arbitrary non-equilibrium composition that happens to equal 930 MeV has no physical meaning. The "critical strangeness" δ also depends on the coordinates chosen; a different parameterisation would give a different "threshold". The real physics content, that two-flavour matter is above iron while three-flavour matter is below it, is the stability-window logic already standard in the literature. The result adds no bound or number to it.
- **Novelty.** I ran one search: "critical strangeness fraction strange quark matter degenerate with iron 56Fe minimum strangeness stability window". It found the standard bag-model stability window: the lower bound on B comes from requiring u,d matter above ⁵⁶Fe, and the upper bound from requiring strange quark matter below ⁵⁶Fe. I found no paper stating a "critical strangeness threshold" in this form. It is probably unpublished because it is a trivial continuity argument, not because it is a new result.
- **Verdict: not worth keeping.** It is an IVT/compactness consequence of the model's continuity assumption plus one witness point. It has no quantitative content and gives no physical meaning to the threshold composition.

Sources:
- [Dense matter in compact stars – pedagogical introduction (arXiv:1001.3294)](https://arxiv.org/pdf/1001.3294)
- [Strange stars with different quark mass scalings (arXiv:0905.3439)](https://arxiv.org/pdf/0905.3439)
- [Stability windows for proto-quark stars (arXiv:1303.5102)](https://arxiv.org/pdf/1303.5102)
- [arXiv:1210.1968](https://arxiv.org/pdf/1210.1968v1)
- [Absolute stability window in magnetized strange quark stars (arXiv:1801.05019)](https://arxiv.org/pdf/1801.05019)
