# Every six-coloring of three-dimensional space has a monochromatic pair at every distance

- Hypothesis: #66 The plane needs seven colors ([file](../../hypotheses/066-the-plane-needs-seven-colors.md), [Lean](../../formal/H066.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [066-every-six-coloring-of-three-dimensional-space-has-a-monochro-try1.lean](066-every-six-coloring-of-three-dimensional-space-has-a-monochro-try1.lean)

## Result
Take any real number r > 0 and any coloring of Euclidean 3-space ℝ³ with six colors. Then some two points at distance exactly r have the same color. So six colors can never color space in a way that keeps every pair at distance r in different colors. For r = 1 this says the chromatic number of ℝ³ is at least 7.

## How it follows from the hypothesis
1. Embed the plane in space as the plane z = 0, using `emb p = p₀·e₀ + p₁·e₁`. Its coordinates are (p₀, p₁, 0).
2. `emb` preserves distances: `dist (emb p) (emb q) = dist p q`. The two Euclidean sums agree because the third coordinate contributes `dist 0 0 ^ 2 = 0`.
3. Fix r > 0 and a coloring c of ℝ³ with six colors. Pull it back to a coloring of the plane: `p ↦ c (r • emb p)`.
4. By the hypothesis, this plane coloring has two points x, y with `dist x y = 1` and the same color. So `r • emb x` and `r • emb y` have the same color under c.
5. Their distance is `‖r‖ · dist (emb x) (emb y) = r · dist x y = r · 1 = r`. This uses `dist_smul₀` and step 2.

## Why the hypothesis is needed
For r = 1, the result says three-dimensional space needs at least seven colors. That question is open, because the known lower bounds for the chromatic number of ℝ³ do not reach 7. So the result cannot be proved from what is known today. In the argument above, the seventh color comes entirely from the planar hypothesis. Scaling then extends the statement from distance 1 to every distance r.

```lean
/-- Euclidean three-dimensional space. -/
abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)

/-- For every distance `r > 0`, every coloring of three-dimensional space with six
colors has two points at distance exactly `r` with the same color. -/
def Result : Prop :=
  ∀ r : ℝ, 0 < r → ∀ c : Space3 → Fin 6, ∃ x y : Space3, dist x y = r ∧ c x = c y
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says exactly what `Result` says: for every r > 0, every 6-colouring of ℝ³ has two points at distance r with the same colour. The commentary that r = 1 gives χ(ℝ³) ≥ 7 is also correct.
- **From wild: no, for two reasons.**
  - **The hypothesis is used trivially.** The proof embeds the plane in space, which preserves distances, and then rescales. That is the folklore fact that χ(ℝ²) ≤ χ(ℝ³), plus the fact that a coloring problem at distance r is the same as at distance 1 after scaling. `Result` is just a weaker form of the hypothesis. Nothing about the plane is used beyond its sitting inside ℝ³ as a subspace, so the hypothesis is decorative.
  - **The writeup's "why the hypothesis is needed" section seems to be out of date.** It says χ(ℝ³) ≥ 7 is open, with the best known lower bound being 6 (Nechushtan 2002). But the arXiv paper 2610.18907 (October 2026), "Ordinary and measurable colorings of Euclidean three-space", says in its abstract that the ordinary and measurable chromatic numbers of ℝ³ are equal and lie between 7 and 15. If that holds, the r = 1 case is a recent unconditional result, and scaling gives every r > 0. So `Result` would follow from known mathematics with no hypothesis at all. Caveat: I only read the abstract, not the proof, and it is a recent preprint.
- **Novelty.** Even without that preprint, "the planar bound passes up to higher dimensions" is a standard remark, so the statement is KNOWN either way.
- **Searches.** "chromatic number of three-dimensional space lower bound 6 Nechushtan", plus a fetch of the arXiv abstract.
- **Sources:**
  - [Nechushtan, On the space chromatic number](https://www.cs.umd.edu/users/gasarch/RLINES/oren.pdf)
  - [arXiv 2208.02230, On the chromatic numbers of 3-dimensional slices](https://arxiv.org/pdf/2208.02230)
  - [arXiv 2610.18907, Ordinary and measurable colorings of Euclidean three-space](https://arxiv.org/abs/2610.18907)

Verdict: not worth keeping.
