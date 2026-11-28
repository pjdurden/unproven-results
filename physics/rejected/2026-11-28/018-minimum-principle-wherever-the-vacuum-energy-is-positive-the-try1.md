# Minimum principle: wherever the vacuum energy is positive, the potential has no interior basin

- Hypothesis: #18 Stable dark energy is forbidden ([file](../../hypotheses/018-stable-dark-energy-is-forbidden.md), [Lean](../../formal/H018.lean))
- Date: 2026-11-28
- Status: REJECTED
- Lean: [018-minimum-principle-wherever-the-vacuum-energy-is-positive-the-try1.lean](018-minimum-principle-wherever-the-vacuum-energy-is-positive-the-try1.lean)

## Result
Take any closed ball in field space (any center, any radius r > 0) on which the scalar potential is strictly positive. Then the lowest value of V on that ball is reached at a point of the boundary sphere.

So a positive potential behaves like a superharmonic function: it obeys a minimum principle. No region of field space with positive vacuum energy can hold a well that is lower than everything on its edge. If you are anywhere in a positive-energy patch, there is always a way down that leads out through the patch's boundary. Positive dark energy cannot be trapped in any bounded region of moduli space. Every field-space region with positive vacuum energy "leaks" at its edge.

## How it follows from the hypothesis
1. V is C², so it is continuous.
2. Field space ℝⁿ is a proper metric space, so the closed ball is compact. The ball is nonempty because it contains its center. By the extreme value theorem, V restricted to the ball attains its minimum at some point y.
3. Suppose y were not on the boundary sphere. Since dist(y, c) ≤ r and dist(y, c) ≠ r, we get dist(y, c) < r, so y lies in the open ball.
4. The open ball is a neighbourhood of y and sits inside the closed ball. So the closed ball is a neighbourhood of y, and the minimum of V on the ball is a local minimum of V on all of field space.
5. By assumption V(y) > 0, so y would be a metastable de Sitter vacuum. The hypothesis rules this out, so y lies on the sphere.

## Why the hypothesis is needed
Without the swampland conjecture, a positive cosmological constant is allowed. Take the world from `notAlways`: no moduli (n = 0), constant potential V = 3, Mpl = 1, H = 1. This is a pure de Sitter universe, and it satisfies the Klein–Gordon and Friedmann equations. Field space is the single point 0. V > 0 on the ball of radius 1 around 0, but the sphere of radius 1 is empty, because every point is at distance 0. So no boundary point can carry the minimum, and the Result fails. More generally, any potential with a positive local minimum breaks the Result on a small ball around that minimum. The minimum principle is exactly the statement that such de Sitter wells cannot exist.

```lean
/-- Minimum principle for positive potentials: on every closed ball of field space on which
the vacuum energy is positive, the minimum of `V` over the ball is attained on its boundary
sphere. -/
def Result (w : World) : Prop :=
  ∀ (c : Fin w.n → ℝ) (r : ℝ), 0 < r →
    (∀ x ∈ Metric.closedBall c r, 0 < w.V x) →
    ∃ y ∈ Metric.sphere c r, ∀ x ∈ Metric.closedBall c r, w.V y ≤ w.V x
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The first paragraph of the English describes Result correctly. The second paragraph claims more than Result proves:
  - "There is always a way down that leads out through the patch's boundary": a minimum on the sphere does not give a descending path from an arbitrary interior point to the boundary.
  - "Positive dark energy cannot be trapped in any bounded region": Result says nothing about how the field moves over time. The KG and Friedmann fields are never used.
  - "Behaves like a superharmonic function": this is wrong. Superharmonicity is a condition on the Laplacian. Here the only condition is that no local minimum is positive, which is much weaker. These overstatements are enough for a NO.
  - The line "the minimum principle is exactly the statement that such de Sitter wells cannot exist" is also false. Result does not imply Hypothesis. A non-strict positive local minimum, such as a V that is constant on a neighbourhood, still has its minimum on the sphere when n ≥ 1.
- **From the wild part.** Result is just the hypothesis restated in contrapositive form, plus textbook analysis. A continuous function on a compact ball attains its minimum. A minimum at an interior point is a local minimum. The hypothesis says there is no positive local minimum, so the minimum is on the boundary. This is the same as "no positive local min," limited to balls where V > 0. No physics content is used beyond the literal statement "no positive local min of V." The cosmological fields (φ, H, the KG equations, the Friedmann constraint) are decorative.
- **The `notAlways` example** shows only a degenerate case. With n = 0, the sphere is empty, so Result fails without any physics.
- **Novelty.** The step from "no interior local minimum" to "the minimum is on the boundary" is a standard exercise. The literature already says the dS conjecture forbids positive local minima, for example in [Lectures on the string landscape and the Swampland](https://arxiv.org/pdf/2212.06187) and [OOSV 1806.08362](https://ar5iv.labs.arxiv.org/html/1806.08362). I found no paper stating this exact boundary form, and none would be needed because it is immediate. Other sources checked: [Andriot–Roupec 1811.08889](https://ar5iv.arxiv.org/html/1811.08889) and [Palti review 1903.06239](https://arxiv.org/pdf/1903.06239).
- **Verdict:** don't keep it. It is a restatement of the hypothesis with an English gloss that claims too much.
