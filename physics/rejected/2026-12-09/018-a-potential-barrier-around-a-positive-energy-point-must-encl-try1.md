# A potential barrier around a positive-energy point must enclose a point of non-positive energy

- Hypothesis: #18 Stable dark energy is forbidden ([file](../../hypotheses/018-stable-dark-energy-is-forbidden.md), [Lean](../../formal/H018.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [018-a-potential-barrier-around-a-positive-energy-point-must-encl-try1.lean](018-a-potential-barrier-around-a-positive-energy-point-must-encl-try1.lean)

## Result

Take any point `c` of field space where the vacuum energy is positive, `V(c) > 0`. Suppose `c` is completely surrounded by a barrier: on the sphere of radius `r > 0` around `c`, the potential is everywhere strictly higher than `V(c)`. Then somewhere strictly inside that sphere the potential is zero or negative: there is an `x` with `|x - c| < r` and `V(x) ≤ 0`.

Physically, a positive-energy false vacuum cannot be fully trapped. If a potential well has positive energy at its centre and walls higher than that on every side, it must dip down to Minkowski or anti-de Sitter energy (`V ≤ 0`) before the walls. This is a statement about the whole enclosed region of field space, while the hypothesis only talks about local minima.

## How it follows from the hypothesis

1. The closed ball `B = closedBall c r` in `ℝⁿ` is compact, and it is nonempty because it contains `c`.
2. `V` is `C²`, so it is continuous. By the extreme value theorem, `V` reaches its minimum over `B` at some point `m ∈ B`.
3. Because `c ∈ B`, we get `V(m) ≤ V(c)`.
4. `m` is not on the boundary sphere. If it were, the barrier condition would give `V(c) < V(m)`, which contradicts step 3. So `|m - c| < r` and `m` lies in the open ball.
5. The open ball is a neighbourhood of `m`, and `V(m) ≤ V(y)` for every `y` in it. So `m` is a local minimum of `V`.
6. By the hypothesis, no local minimum has positive energy. So `V(m) ≤ 0`, and `x = m` is the point we need.

## Why the hypothesis is needed

Take the world with no scalar fields (`n = 0`), the constant potential `V = 3`, `Mpl = 1` and `H = 1`. In a zero-dimensional field space every sphere of positive radius is empty, so the barrier condition holds trivially. Also `V(c) = 3 > 0`. But no point has `V ≤ 0`, so the Result fails. This world has a positive-energy local minimum (a stable de Sitter vacuum), which is exactly what the hypothesis rules out.

```lean
/-- Any positive-energy point of field space fully enclosed by a strictly higher potential
barrier must have a point of non-positive vacuum energy strictly inside the barrier. -/
def Result (w : World) : Prop :=
  ∀ (c : Fin w.n → ℝ) (r : ℝ), 0 < r → 0 < w.V c →
    (∀ x ∈ Metric.sphere c r, w.V c < w.V x) →
    ∃ x ∈ Metric.ball c r, w.V x ≤ 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** The English says what `Result` says: given V(c) > 0, r > 0 and V > V(c) everywhere on the sphere of radius r, some point in the open ball has V ≤ 0. The physics gloss ("must dip to Minkowski/AdS before the walls") is fair. One caveat: with n = 0 the sphere is empty, so `Result` then says no point has V > 0. That is a quirk of the formalisation, not an overclaim in the English.
- **Not from the wild part.** This is the hypothesis restated, not a consequence of it. By the extreme value theorem, the minimum of V on the compact ball avoids the sphere, so it is an interior point and therefore a local minimum. That is standard real analysis. The hypothesis is then applied once, to that one point. The converse also nearly holds: any strict positive local minimum gives such a barrier. So `Result` is just "no positive local minimum" with "local minimum" swapped for "trapped by a barrier", which is the textbook way to describe a false vacuum.
- Nothing in the World structure is used: not KG, not Friedmann, not Mpl, not φ or H, and not the C² condition beyond continuity. None of the content specific to quantum gravity or the swampland is used either, such as the gradient bound |∇V| ≥ cV/Mpl or the refined Hessian condition. No "rolling" dynamics are derived. The physics content is the same as the input: no metastable dS vacuum.
- **Searches.** I ran one search, for the swampland dS conjecture together with "no local minimum, positive potential, barrier must enclose AdS/Minkowski point". The reviews it found state the conjecture as forbidding positive local minima (arXiv:2212.06187, arXiv:2512.14389). The refined version is arXiv:1811.08889, and the original paper is arXiv:1806.08362. The closest related result is arXiv:1902.04559, which allows false dS vacua when an AdS vacuum exists. That is a different claim. I found no paper stating this barrier version, but it is a one-step topological reformulation, so the lack of a citation says nothing about whether it is new.
- **Verdict:** don't keep it. It is correct, but it is the hypothesis rephrased through the extreme value theorem.

Sources:
- [arXiv:1806.08362 (Obied–Ooguri–Spodyneiko–Vafa)](https://pdf.arxiv.org/pdf/1806.08362)
- [arXiv:2212.06187 (Lectures on the string landscape and the Swampland)](https://arxiv.org/pdf/2212.06187)
- [arXiv:1811.08889 (Further refining the dS swampland conjecture)](https://arxiv.org/pdf/1811.08889)
- [arXiv:1902.04559 (Higgs near-criticality from a dS swampland-like condition)](https://ar5iv.labs.arxiv.org/html/1902.04559)
- [arXiv:2512.14389 (Holography and the Swampland)](https://arxiv.org/pdf/2512.14389)
- [arXiv:1903.06239 (The Swampland: Introduction and Review)](https://arxiv.org/pdf/1903.06239)
