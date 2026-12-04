# Strict minimum principle: positive vacuum energy can always roll downhill to the edge of any field-space ball

- Hypothesis: #18 Stable dark energy is forbidden ([file](../../hypotheses/018-stable-dark-energy-is-forbidden.md), [Lean](../../formal/H018.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [018-strict-minimum-principle-positive-vacuum-energy-can-always-r-try2.lean](018-strict-minimum-principle-positive-vacuum-energy-can-always-r-try2.lean)

## Result
Take any closed ball in multi-field space on which the potential is strictly positive. At every interior point x there is a point y on the boundary sphere where the potential is strictly lower: V(y) < V(x). So a potential with positive vacuum energy follows a strict minimum principle, the same kind of principle that superharmonic functions follow. No region of positive vacuum energy is energetically closed off. Every interior configuration has a strictly downhill exit to the edge of any ball around it, at every scale and in any number of fields. A pure cosmological constant breaks this, so V ≡ const > 0 cannot occur. The Lean file also proves the converse, so the minimum principle is equivalent to the hypothesis.

## How it follows from the hypothesis
1. (`noInteriorMin`) Suppose a point z in the open ball minimises V over the closed ball. The closed ball is a neighbourhood of z, so z is a local minimum of V. V is positive on the ball, so V(z) > 0. That gives a metastable de Sitter vacuum, which the hypothesis forbids.
2. V is twice continuously differentiable, so it is continuous. Field space ℝⁿ is proper, so the closed ball is compact. Since V is continuous on a compact set, it attains a minimum m on the closed ball.
3. By step 1, m is not in the open ball. It lies in the closed ball, so it lies on the sphere: dist(m, c) = r.
4. V(m) ≤ V(x) because m is the minimum. If V(m) = V(x), then the interior point x would also minimise V over the closed ball, and step 1 rules that out. So V(m) < V(x), and y = m is the required boundary point.
5. (Converse) Suppose p is a local minimum with V(p) > 0. Choose ε > 0 such that V ≥ V(p) on the ε-ball, and apply the Result to the closed ball of radius ε/2 around p. It gives a point y on the sphere with V(y) < V(p). But y lies inside the ε-ball, where V(y) ≥ V(p). This is a contradiction.

## Why the hypothesis is needed
A one-field world with pure cosmological constant V ≡ 3, Mpl = 1, φ ≡ 0 and H ≡ 1 satisfies the Klein–Gordon equation and the Friedmann constraint (3·1·1 = 0 + 3). Take the unit ball around 0. V is positive on it, but no point of the sphere has V < 3 = V(0), so the Result fails. This is exactly the de Sitter vacuum that the conjecture forbids.

```lean
/-- Strict minimum principle for positive vacuum energy: on any closed field-space ball where
the potential is everywhere positive, each interior value is strictly undercut somewhere on
the boundary sphere. -/
def Result (w : World) : Prop :=
  ∀ (c : Fin w.n → ℝ) (r : ℝ),
    (∀ q ∈ Metric.closedBall c r, 0 < w.V q) →
    ∀ x ∈ Metric.ball c r, ∃ y ∈ Metric.sphere c r, w.V y < w.V x
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English overclaims. Result is a purely static statement: inside any closed ball where V > 0, every interior point x has some point y on the sphere with V(y) < V(x). It says nothing about rolling, dynamics, paths, or a "downhill exit". It does not say a monotone path from x reaches y, and it does not mention the Klein–Gordon or Friedmann fields at all. The headline "positive vacuum energy can always roll downhill to the edge" and the phrase "a strictly downhill exit" add dynamical content that Result does not contain. The comparison to superharmonic functions is also loose. A superharmonic function satisfies a minimum principle because of a PDE inequality. Here the principle holds only because there are no positive local minima, which is a different and weaker condition. The claim that the two are equivalent is about a separate converse lemma, not about Result.
- **FROM_WILD.** Result is the hypothesis restated. For a continuous function on ℝⁿ, "no local minimum with V > 0" is equivalent to "on every ball where V > 0, the minimum lies only on the boundary and is strictly lower than every interior value". The proof uses only basic facts: a continuous function on a compact set attains its minimum, and an interior minimiser is a local minimiser. The authors prove the converse themselves (step 5), which confirms Result carries no content beyond the hypothesis. No physics is used. The World structure (fields, Klein–Gordon equation, Friedmann constraint, Mpl) plays no part apart from V being continuous. The conjecture's actual content, the bound |∇V| ≥ c·V/Mpl with c of order 1, is not used. Only the qualitative "no positive local minimum" form appears, and this is how the hypothesis was written in Lean in the first place. The counterexample (V ≡ 3) just shows that Result fails when the hypothesis is removed, which is expected of a restatement.
- **NOVELTY.** This is a textbook fact from analysis: a continuous function on a compact set reaches its minimum, and the global minimum is either an interior local minimum or lies on the boundary. One standard search found no source stating the strict version under this name, but the strict version follows in one line from the same argument. Verdict: do not keep. It adds no physics.
- Sources: [Wikipedia: Maximum and minimum](https://en.wikipedia.org/wiki/Maximum_and_minimum), [OSU Ximera: compact region](https://ximera.osu.edu/mklynn2/multivariable/content/04_5_compact_region/compact_region), [Harvard Math 21a lecture 30](https://legacy-www.math.harvard.edu/~knill/teaching/math21a2022/handouts/lecture30.pdf), [arXiv 1806.08362](https://arxiv.org/abs/1806.08362)
