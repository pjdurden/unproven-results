# Six-colorings of a Euclidean space of dimension at least 2 have a one-color pair at every distance

- Hypothesis: #66 The plane needs seven colors ([file](../../hypotheses/066-the-plane-needs-seven-colors.md), [Lean](../../formal/H066.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [066-six-colorings-of-a-euclidean-space-of-dimension-at-least-2-h-try1.lean](066-six-colorings-of-a-euclidean-space-of-dimension-at-least-2-h-try1.lean)

## Result
Let E be a real inner product space, of any dimension including infinite, that contains two orthogonal unit vectors. Color E with six colors and pick any r > 0. Then some two points at distance exactly r have the same color.

In the Lean statement, "u and v are orthogonal unit vectors" is written using norms only: ‖u‖ = ‖v‖ = 1 and ‖u + v‖ = ‖u − v‖. The last condition says the parallelogram spanned by u and v has equal diagonals, so it is a rectangle (a square here).

## How it follows from the hypothesis
1. **Lemma `norm_comb_sq`.** If ‖u‖ = ‖v‖ = 1 and ‖u + v‖ = ‖u − v‖, then ‖a u + b v‖² = a² + b² for all real a, b.
   - Expand ‖u ± v‖² with the polarization identities. Comparing the two expansions forces ⟪u, v⟫ = 0.
   - Expand ‖a u + b v‖² the same way. The cross term 2ab⟪u, v⟫ is then 0, and |a|² = a².
2. **Pull the coloring back to the plane.** Given a coloring c of E and r > 0, define a coloring of the plane by g(p) = c(r (p₀ u + p₁ v)).
3. **Use the hypothesis.** It gives plane points x, y with dist(x, y) = 1 and g(x) = g(y).
4. **The map is a scaled isometry.** In the plane, dist(x, y)² = (x₀ − y₀)² + (x₁ − y₁)². So by step 1, the vector w = (x₀ − y₀) u + (x₁ − y₁) v satisfies ‖w‖² = 1, hence ‖w‖ = 1.
5. **Conclude.** The images X = r(x₀u + x₁v) and Y = r(y₀u + y₁v) satisfy X − Y = r w. So dist(X, Y) = r‖w‖ = r, and c(X) = g(x) = g(y) = c(Y).

## Why the hypothesis is needed
Take E to be the plane, u and v the standard basis vectors, and r = 1. Then the Result is exactly the Hypothesis. So the Result is equivalent to the claim that the plane's chromatic number is at least 7, which is open.

Without the hypothesis, the best known bound gives this only with four colors (five, if the claimed proof that five colors fail is correct). The hexagon coloring shows the claim fails with seven colors.

The Result upgrades the claim in two ways:
- **Every distance at once:** it holds for every r > 0, not just distance 1.
- **Every larger space:** it holds in all of ℝⁿ for n ≥ 2 and in every Hilbert space, through an embedding built only from an orthogonal pair given by norms.

```lean
/-- In every real inner product space containing two orthogonal unit vectors
(orthogonality expressed as equal diagonals `‖u + v‖ = ‖u - v‖`), every coloring
with six colors has, for every positive distance `r`, two points at distance
exactly `r` with the same color. -/
def Result : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E),
    ‖u‖ = 1 → ‖v‖ = 1 → ‖u + v‖ = ‖u - v‖ →
    ∀ r : ℝ, 0 < r → ∀ c : E → Fin 6, ∃ x y : E, dist x y = r ∧ c x = c y
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Worth keeping? No.** This adds nothing to the Hypothesis.

- **Match.** The English and the Lean say the same thing. E is any real inner product space, finite or infinite dimensional, with a pair of orthogonal unit vectors, written as equal-norm diagonals. The claim is: for every r > 0, every 6-coloring has a same-colored pair at distance exactly r. One small issue: the title says "dimension at least 2", and the body correctly makes it "contains two orthogonal unit vectors". These mean the same, so the claim doesn't overreach.

- **Not from the wild part. It's the Hypothesis restated.** The English writeup admits this itself: with E = ℝ², the standard basis and r = 1, the Result is exactly the Hypothesis. So the two are equivalent. The only things added are standard reductions:
  - **Any distance r.** Scaling the plane gives this. The chromatic number of the unit-distance graph doesn't depend on which distance you use.
  - **Larger spaces.** Any space containing a copy of the plane inherits the plane's bound, because a coloring of the big space restricts to a coloring of the plane.
  - **The orthogonality lemma.** Equal diagonals forcing ⟪u,v⟫ = 0 is a polarization exercise.

  The hypothesis is used once, on a pulled-back coloring. That is a decorative use.

  Also, in higher dimensions the conclusion is already known without the Hypothesis. Six colors are known to fail in ℝ⁴, where the chromatic number is at least 9 (Exoo et al.). The ℝ³ lower bound is reported as 6, which does not by itself rule out six colors. The plane is the only case where the Hypothesis does any real work, and there the Result is just the Hypothesis.

- **Novelty.** Scale invariance of χ(ℝⁿ) is standard: the Kupavskii paper's formulas give χ(ℝⁿ, r) = χ(ℝⁿ) for every r > 0. My search didn't find a source that states χ(ℝⁿ) ≥ χ(ℝ²) in so many words, but it is the immediate restriction argument above. Search used: "chromatic number of the plane scaling invariance distance r higher dimensions contains plane lower bound".

Sources:
- [Hadwiger–Nelson problem (Wikipedia)](https://en.wikipedia.org/wiki/Hadwiger%E2%80%93Nelson_problem)
- [Kupavskii, arXiv 1306.3921](https://arxiv.org/pdf/1306.3921.pdf)
- [New lower bounds on χ(ℝ^d), d=8..12 (arXiv 1409.1278)](https://arxiv.org/pdf/1409.1278)
- [Exoo, chromatic number of ℝ^n notes](https://www.cs.umd.edu/users/gasarch/RLINES/exoo2.pdf)
- [Gasarch, chromatic number of ℝ^n survey](https://www.cs.umd.edu/users/gasarch/TOPICS/ERT/chromRnshort.pdf)
- [The chromatic number of ℝ^8 is at least 25 (arXiv 2603.14581)](https://arxiv.org/pdf/2603.14581)
- [Wang, Chromatic number of Euclidean plane (arXiv 1507.00025)](https://arxiv.org/pdf/1507.00025)
