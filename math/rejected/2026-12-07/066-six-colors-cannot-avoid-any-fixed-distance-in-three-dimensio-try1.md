# Six colors cannot avoid any fixed distance in three-dimensional space

- Hypothesis: #66 The plane needs seven colors ([file](../../hypotheses/066-the-plane-needs-seven-colors.md), [Lean](../../formal/H066.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [066-six-colors-cannot-avoid-any-fixed-distance-in-three-dimensio-try1.lean](066-six-colors-cannot-avoid-any-fixed-distance-in-three-dimensio-try1.lean)

## Result
Take any real number r > 0. Color three-dimensional Euclidean space with six colors in any way. Then some two points at distance exactly r have the same color. In other words, for every r > 0, the graph on ℝ³ that joins points at distance r has chromatic number at least 7.

## How it follows from the hypothesis
1. Define a map `emb` from the plane into ℝ³ by (a, b) ↦ (a, b, 0).
2. `emb` preserves distances. Write both distances with `EuclideanSpace.dist_eq` as square roots of coordinate sums, then expand the sums over `Fin 3` and `Fin 2`. The third coordinate adds dist(0, 0)² = 0, so the two sides are equal.
3. Fix r > 0 and a 6-coloring c of ℝ³. Build a 6-coloring of the plane by giving p the color c(r · emb p).
4. By the hypothesis, there are points x and y in the plane with dist x y = 1 and the same color under this plane coloring. That means r · emb x and r · emb y have the same color under c.
5. Scaling by r multiplies distances by |r| = r (`dist_smul₀`). So dist(r · emb x, r · emb y) = r · dist(emb x, emb y) = r · dist(x, y) = r · 1 = r.

## Why the hypothesis is needed
The best published lower bound for the chromatic number of ℝ³ is 6. That bound only says five colors do not suffice. Whether six colors can avoid a monochromatic unit distance in 3-space is open, and the same question at every scale r is equivalent to it. The argument above settles it only because the planar 6-color claim is assumed. A proof of the Result without the hypothesis would raise the known lower bound for 3-space.

```lean
/-- Embedding of the plane into three-space as the plane z = 0. -/
def emb (p : Plane) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (![p 0, p 1, 0] : Fin 3 → ℝ)

/-- For every distance r > 0, every 6-coloring of three-dimensional Euclidean space
has two points at distance exactly r with the same color. -/
def Result : Prop :=
  ∀ r : ℝ, 0 < r → ∀ c : EuclideanSpace ℝ (Fin 3) → Fin 6,
    ∃ x y : EuclideanSpace ℝ (Fin 3), dist x y = r ∧ c x = c y
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says what the Lean `Result` says and nothing more: for every r > 0, every 6-coloring of ℝ³ has two points at distance exactly r with the same color. Restating it as "the distance-r graph on ℝ³ has chromatic number at least 7" is equivalent. One problem sits outside the claim itself: the "Why the hypothesis is needed" section says the best published lower bound for ℝ³ is 6 and that the 6-color question is open. That looks out of date (see below).
- **From the wild part: no.** The Result is a trivial weakening of the hypothesis. It uses two standard facts: χ(ℝ²) ≤ χ(ℝ³), because a plane sits inside 3-space, and the distance-r graph is the same for every r, because you can rescale. The hypothesis is used once, through an embedding and a scaling; there is no real argument on top of it. Worse, the Result now seems to hold without the hypothesis. arXiv:2610.18907, "Ordinary and measurable colorings of Euclidean three-space" (Oct 2026), says in its abstract that the ordinary and measurable chromatic numbers of ℝ³ "both lie between 7 and 15". If that holds up, χ(ℝ³) ≥ 7 is known and the Result follows directly by scaling, so it does not rest on the planar 6-color conjecture at all. This is a preprint I have not checked, but even without it, the trivial reduction alone means NO.
- **Novelty.** χ(ℝ²) ≤ χ(ℝ³) and scale invariance are folklore. Nechushtan (2002) proved χ(ℝ³) ≥ 6; it is still cited as the best bound in surveys up to 2025. The 2026 preprint above claims ≥ 7, which would make the Result an unconditional known statement.
- **Verdict.** Not worth keeping. It is a near-restatement of the hypothesis, and it is probably already known unconditionally.

Sources:
- [arXiv:2610.18907 – Ordinary and measurable colorings of Euclidean three-space](https://arxiv.org/pdf/2610.18907)
- [Nechushtan note (UMD)](https://www.cs.umd.edu/users/gasarch/RLINES/oren.pdf)
- [arXiv:2208.02230 – On the chromatic numbers of 3-dimensional slices](https://arxiv.org/pdf/2208.02230)
- [arXiv:2501.18527 – Neural Discovery in Mathematics](https://arxiv.org/pdf/2501.18527)
- [arXiv:1509.01595](https://arxiv.org/pdf/1509.01595)
- [Hadwiger–Nelson problem (Wikipedia)](https://en.wikipedia.org/wiki/Hadwiger%E2%80%93Nelson_problem)
