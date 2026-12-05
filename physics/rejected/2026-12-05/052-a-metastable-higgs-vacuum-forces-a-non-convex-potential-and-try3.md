# A metastable Higgs vacuum forces a non-convex potential and an unbounded wall Lorentz factor

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [052-a-metastable-higgs-vacuum-forces-a-non-convex-potential-and-try3.lean](052-a-metastable-higgs-vacuum-forces-a-non-convex-potential-and-try3.lean)

## Result

In every world where the hypothesis holds:

1. **The potential is not convex.** The Standard Model potential `V` cannot be a convex function on ℝ. This matters because the exact one-particle-irreducible effective potential, defined as a Legendre transform, is always convex. So the metastability claim only makes sense for the perturbative RG-improved potential. It cannot hold for the exact convex effective action.
2. **The wall's Lorentz factor grows without bound.** The bubble wall's Lorentz factor is γ(t) = 1/√(1 − u(t)²), where u(t) is the wall speed. It is finite at every moment because the wall stays slower than light. Even so, γ(t) tends to +∞. The wall therefore never reaches light speed, but its boost, and with it the energy per unit wall area, exceeds any bound.

## How it follows from the hypothesis

1. The hypothesis gives a field value φ with V(φ) < V(v). The World structure gives that v is a local minimum of V.
2. Suppose V were convex. Consider the path x(t) = (1 − t)v + tφ. It is continuous and starts at v, so for every small t > 0 the local-minimum property gives V(v) ≤ V(x(t)).
3. Fix one such t with 0 < t < 1. Convexity gives V(x(t)) ≤ (1 − t)V(v) + tV(φ). Because V(φ) < V(v), the right side is strictly less than V(v). This contradicts step 2, so V is not convex.
4. The hypothesis gives u(t) → 1. Hence 2c²(1 − u(t)) → 0 for any constant c ≥ 1, so eventually 2c²(1 − u(t)) < 1.
5. Using 0 ≤ u < 1, we have c²(1 − u²) = 2c²(1 − u) − c²(1 − u)². This is less than 1, so (c·√(1 − u²))² < 1 and therefore c·√(1 − u²) ≤ 1. That means γ(t) ≥ c.
6. Take c = max(b, 1) for an arbitrary bound b. Then eventually γ(t) ≥ b, so γ tends to +∞.

## Why the hypothesis is needed

Take a world with a constant potential, Γ = 0, and a wall at rest (wall speed 0). It satisfies every World axiom.

- A constant potential is convex, so clause 1 fails.
- γ is identically 1, so clause 2 fails.

The Lean proof uses the second failure. Clause 1 depends on the lower vacuum the hypothesis provides. Clause 2 depends on the wall reaching light speed in the limit.

```lean
/-- Lorentz factor of the true-vacuum bubble wall at time `t` after nucleation. -/
def lorentz (w : World) (t : ℝ) : ℝ := 1 / Real.sqrt (1 - w.wallSpeed t ^ 2)

/-- The Higgs potential is not convex, and the bubble wall's Lorentz factor
(finite at every time, since the wall is subluminal) grows without bound. -/
def Result (w : World) : Prop :=
  ¬ ConvexOn ℝ Set.univ w.V ∧
  Filter.Tendsto (lorentz w) Filter.atTop Filter.atTop
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**Match.** The two headline clauses do match `Result`: V is not convex on ℝ, and the wall's Lorentz factor tends to +∞. The English adds claims the formal statement does not contain:
- "and with it the energy per unit wall area, exceeds any bound." Wall energy, tension and area appear nowhere in `World` or `Result`.
- "the metastability claim only makes sense for the perturbative RG-improved potential. It cannot hold for the exact convex effective action." This is a physics interpretation, not something Lean proved. `V` is just a function ℝ → ℝ with a doc-comment label.

Under the "no more" rule, that is NO.

**From the wild part.** Neither clause uses the wild content of the hypothesis (Γ > 0, a lifetime of about 10^139 years, actual tunnelling).
- Clause 1 is elementary: a function with a local minimum at v and a strictly lower value somewhere else cannot be convex. It uses only `∃ φ, V φ < V v` plus the modelling axiom `v_localMin`.
- Clause 2 restates `wallSpeed → 1` through the continuous map u ↦ 1/√(1−u²). The `wall_subluminal` axiom only keeps γ finite. The physics of a wall approaching light speed is assumed directly in the hypothesis, not derived.
- The Γ conjunct and the τ ∈ [10^138, 10^140] conjunct are never used. The result is the same whether the lifetime is 10^139 years or 1 second.

So the hypothesis is used in a decorative, restating way.

**Novelty.** Both facts are textbook.
- The exact 1PI effective potential is convex because it is defined as a Legendre transform. Perturbative potentials with a false vacuum are therefore non-convex, a well-known tension discussed in the literature below.
- A wall speed tending to c with γ growing without bound is the standard "runaway wall" behaviour in vacuum decay (Coleman 1977; Coleman–De Luccia). It is also just the definition of γ.

Search (one query): "effective potential convexity Legendre transform metastable vacuum non-convex perturbative potential bubble wall Lorentz factor runaway". It turned up:
- [arXiv:1811.01948](https://arxiv.org/pdf/1811.01948), a cosmic phase transitions review: effective potentials are "convex by construction" yet often found non-convex.
- [arXiv:1507.02498](https://arxiv.org/pdf/1507.02498): first-order transitions rely on the non-convex "false vacuum" part.
- [arXiv:2203.12543](https://arxiv.org/pdf/2203.12543.pdf): convexity of the effective potential and its effect on bubbles and the decay rate.
- [arXiv:hep-ph/9902264](https://arxiv.org/pdf/hep-ph/9902264): convex effective potential for the Higgs.
- Others: [hep-ph/9708340](https://arxiv.org/pdf/hep-ph/9708340), [1603.01540](https://arxiv.org/pdf/1603.01540), [2205.03140](https://arxiv.org/pdf/2205.03140), [2311.12102](https://arxiv.org/pdf/2311.12102).

That search did not cover the runaway-wall side. The KNOWN verdict there rests on standard vacuum-decay results, not on a source found here.

**Verdict:** do not keep. The result is a near-trivial real-analysis fact plus a restatement of an assumed limit, dressed in physics language. The English oversells it.
