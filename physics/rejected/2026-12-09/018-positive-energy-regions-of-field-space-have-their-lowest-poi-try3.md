# Positive-energy regions of field space have their lowest point on the boundary, and confining potentials bottom out at non-positive energy

- Hypothesis: #18 Stable dark energy is forbidden ([file](../../hypotheses/018-stable-dark-energy-is-forbidden.md), [Lean](../../formal/H018.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [018-positive-energy-regions-of-field-space-have-their-lowest-poi-try3.lean](018-positive-energy-regions-of-field-space-have-their-lowest-poi-try3.lean)

## Result
Take any world that satisfies the hypothesis. Then two things hold.

1. **Minimum principle on positive-energy regions.** Pick any closed cube in field space (a closed ball in the sup norm) with positive radius on which the potential is strictly positive. The lowest value of `V` on that cube is reached somewhere on the cube's boundary. In this respect the potential acts like a superharmonic function: no positive-energy basin can have its bottom strictly inside the region. With a single field, this means every positive stretch of the potential is a single hill or a monotone slope. It can never be a well.
2. **Confining potentials reach non-positive energy.** Suppose `V → +∞` in every direction of field space, meaning `V` tends to `+∞` along the cocompact filter. Then `V` has a global minimum, and the vacuum energy at that minimum is at most zero. So a confining landscape has a Minkowski or anti-de Sitter ground state. Positive dark energy is only possible if some direction lets the fields run away.

## How it follows from the hypothesis
1. `V` is twice continuously differentiable (`C²`), so it is continuous. A closed sup-norm ball in `ℝⁿ` is compact. By the extreme value theorem, `V` reaches its minimum on the ball at some point `p`.
2. Suppose `p` is not on the boundary sphere. Then `dist p c < r`, so `p` lies in the open ball. That makes the closed ball a neighbourhood of `p`, so `p` is a local minimum of `V`.
3. By assumption `V(p) > 0`. Then `p` would be a metastable de Sitter vacuum, which the hypothesis forbids. So `p` lies on the sphere.
4. For the second claim: `V` is continuous and tends to `+∞` along the cocompact filter, so it reaches a global minimum at some point `p`. A global minimum is also a local minimum.
5. If `V(p) > 0`, then `p` would again be a forbidden de Sitter minimum. So `V(p) ≤ 0`.

## Why the hypothesis is needed
Take the world with no scalar fields (`n = 0`), `V ≡ 3`, `H ≡ 1` and `Mpl = 1`. It satisfies the Klein–Gordon equations and the Friedmann constraint. It also has a positive local minimum, so it breaks the hypothesis. Its field space is a single point. Every closed ball of radius 1 is that point, and the ball's boundary sphere is empty. The potential is positive on the ball, but no boundary point reaches the minimum, so the minimum principle fails.

The converse fails too. With one field and a constant positive potential, the Result holds but the hypothesis is violated. So the Result is strictly weaker than the hypothesis and is not just a rewording of it.

```lean
/-- Positive-energy regions have their minimum on the boundary, and confining potentials
have a global minimum with non-positive vacuum energy. -/
def Result (w : World) : Prop :=
  (∀ (c : Fin w.n → ℝ) (r : ℝ), 0 < r →
      (∀ x ∈ Metric.closedBall c r, 0 < w.V x) →
      ∃ q ∈ Metric.sphere c r, ∀ x ∈ Metric.closedBall c r, w.V q ≤ w.V x) ∧
  (Filter.Tendsto w.V (Filter.cocompact (Fin w.n → ℝ)) Filter.atTop →
      ∃ p, w.V p ≤ 0 ∧ ∀ x, w.V p ≤ w.V x)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**Match.** The two numbered claims follow the Lean `Result` closely. The distance on `Fin n → ℝ` is the sup norm, so "closed cube" is the right reading of `Metric.closedBall`. "Confining" is `Tendsto V cocompact atTop`. The global minimum with V ≤ 0 matches. Both separation examples work: in the n=0 world the sphere is empty, and with one field and a constant positive V, part 2 is vacuous and part 1 holds. Some of the English goes beyond the Lean statement:
- "Acts like a superharmonic function" is only an analogy. The Result says nothing about a Laplacian.
- "Positive dark energy is only possible if some direction lets the fields run away" is commentary, not something `Result` states.

The core statements still match, so I'm giving MATCH a narrow YES.

**From the wild part: NO.** The Result is the hypothesis plus textbook analysis.
- Part 1: by the extreme value theorem, V has a minimum on a compact ball. If that minimum is inside the ball, it is a local minimum, and the hypothesis says a local minimum can't have V > 0. So the minimum is on the boundary. This is just the hypothesis ("no local minimum with V > 0") restated for balls.
- Part 2: a continuous coercive function has a global minimum. That minimum is also a local minimum, so the hypothesis gives V ≤ 0. This is the hypothesis applied to one point.
- The physics fields (Klein–Gordon, Friedmann, H, φ, Mpl) are never used. Only the continuity of V matters.
- Showing that the Result is strictly weaker than the hypothesis only proves it is a weakening, not that it has real content. Nothing here depends on quantum gravity. It is "no positive local minima", restated through compactness.

**Novelty: KNOWN.** The de Sitter conjecture is usually stated as "no stable or metastable local minimum with V > 0". It is set up to hold trivially when V ≤ 0, so Minkowski and AdS minima are allowed. A confining potential under the conjecture therefore having an AdS or Minkowski ground state is immediate and common knowledge. I found no paper stating it as a separate theorem because it is too trivial to publish. One search: "swampland de Sitter conjecture no positive local minimum … Minkowski or AdS ground state".

**Verdict:** not worth keeping. It's a restatement plus compactness, and nothing physical depends on it.

Sources:
- [Obied–Ooguri–Spodyneiko–Vafa, arXiv:1806.08362](https://arxiv.org/abs/1806.08362)
- [Distance and de Sitter Conjectures on the Swampland (ar5iv 1810.05506)](https://ar5iv.labs.arxiv.org/html/1810.05506)
- [de Sitter Swampland, H0 tension & observation, arXiv:1807.07451](https://arxiv.org/pdf/1807.07451)
- [Flux Compactifications, dS Vacua and the Swampland, arXiv:2203.10125](https://arxiv.org/pdf/2203.10125)
