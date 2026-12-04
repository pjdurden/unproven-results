# Every plane in a proper unit-distance coloring of 3-space shows more than six colors

- Hypothesis: #66 The plane needs seven colors ([file](../../hypotheses/066-the-plane-needs-seven-colors.md), [Lean](../../formal/H066.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [066-every-plane-in-a-proper-unit-distance-coloring-of-3-space-sh-try2.lean](066-every-plane-in-a-proper-unit-distance-coloring-of-3-space-sh-try2.lean)

## Result
Color Euclidean 3-space with any set of colors so that no two points at distance 1 get the same color. Then every plane in 3-space contains points of more than six different colors.

So a proper coloring of 3-space with only six colors is impossible, and the chromatic number of 3-space is at least 7. The best proved lower bound for 3-space is 6, so this 3D bound is currently open.

## How it follows from the hypothesis
1. Fix a proper unit-distance coloring `c` of 3-space and a plane `{p + a u + b v}`, where `u` and `v` are orthonormal. Suppose, for contradiction, that the set `S` of colors appearing on this plane has at most 6 elements.
2. Then `S` is finite and its cardinality is at most 6. Composing the enumeration `S ≃ Fin |S|` with the inclusion `Fin |S| → Fin 6` gives a map `f` from colors to `Fin 6` that is injective on `S`.
3. Define `emb w = p + w₀ u + w₁ v`, which maps the plane `ℝ²` into 3-space. Because `u` and `v` are orthonormal, `‖a u + b v‖² = a² + b²` (lemma `norm_comb`). So `emb` preserves distances (lemma `emb_dist`).
4. The map `w ↦ f (c (emb w))` is a 6-coloring of `ℝ²`. By the hypothesis there are points `x, y` with `dist x y = 1` and `f (c (emb x)) = f (c (emb y))`.
5. Both colors lie in `S`, and `f` is injective on `S`, so `c (emb x) = c (emb y)`. By step 3, `dist (emb x) (emb y) = 1`. This contradicts the properness of `c`.

## Why the hypothesis is needed
Without the hypothesis, the Result would still give χ(ℝ³) ≥ 7 directly, and that is open: the known lower bound for 3-space is 6. Even the weaker claim that every plane shows at least 5 colors would need the bound χ(ℝ²) ≥ 5, which Mathlib does not have. The Hadwiger–Nelson hypothesis is what forces every planar slice of a proper coloring of space to carry seven colors.

```lean
/-- Euclidean 3-space. -/
abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)

/-- In any coloring of 3-space (with any set of colors) having no two points at
distance 1 with the same color, every plane `{p + a u + b v}` (`u, v` orthonormal)
carries more than six distinct colors. -/
def Result : Prop :=
  ∀ (ι : Type) (c : Space3 → ι), (∀ x y : Space3, dist x y = 1 → c x ≠ c y) →
    ∀ p u v : Space3, ‖u‖ = 1 → ‖v‖ = 1 → @inner ℝ Space3 _ u v = 0 →
      6 < (Set.range fun ab : ℝ × ℝ => c (p + ab.1 • u + ab.2 • v)).encard
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement says the same thing as `Result`. It says that in any proper unit-distance coloring of ℝ³, with any color type, every affine plane spanned by an orthonormal pair shows more than 6 colors. That is what `6 < encard(range …)` says. The context claims are also accurate: the best proved lower bound is χ(ℝ³) ≥ 6 (Nechushtan 2002), so χ(ℝ³) ≥ 7 is open.
- **From_wild: NO.** `Result` is just the Hypothesis carried into 3-space. Any plane in ℝ³ is an isometric copy of ℝ², so a proper coloring of ℝ³ is still proper on each plane. "Every plane shows ≥ 7 colors" is the Hypothesis χ(ℝ²) ≥ 7 applied to each plane, stated for an arbitrary color type. The proof adds only routine steps: an isometric embedding (`norm_comb` / `emb_dist`) and reducing a set of at most 6 colors to `Fin 6`. It also adds nothing to the wild part. The headline χ(ℝ³) ≥ 7 is a consequence of the folklore fact χ(ℝⁿ) ≥ χ(ℝᵐ) for n ≥ m, so it is a restated special case of the Hypothesis and not a new consequence. The note "the 3D bound is open" makes it sound like the Hypothesis says something new about 3-space, but χ(ℝ³) ≥ χ(ℝ²) is immediate.
- **Novelty: KNOWN.** The monotonicity of the chromatic number under dimension is standard, and the step from χ(ℝ²) ≥ 7 to χ(ℝ³) ≥ 7 is folklore. I searched for "χ(R³) lower bound 6 Nechushtan" and "χ(R³) ≥ χ(R²) monotone". None of the results states the inequality outright; that it follows by restricting to a plane is my own reasoning. They do confirm the current ℝ³ bounds (≥ 6 by Nechushtan, ≤ 15 by Coulson and by Radoičić–Tóth).
- **Verdict:** don't keep it. It's a correct formalization of a trivial corollary.

Sources:
- [Nechushtan, "On the space chromatic number" (UMD mirror)](https://www.cs.umd.edu/users/gasarch/RLINES/oren.pdf)
- [On the chromatic numbers of 3-dimensional slices (arXiv 2208.02230)](https://arxiv.org/pdf/2208.02230)
- [Ordinary and measurable colorings of Euclidean three-space (arXiv 2610.18907)](https://arxiv.org/pdf/2610.18907)
- [Coulson, upper bound 15 (UMD mirror)](https://www.cs.umd.edu/users/gasarch/RLINES/coulson1.pdf)
- [Hadwiger–Nelson problem (Wikipedia)](https://en.wikipedia.org/wiki/Hadwiger%E2%80%93Nelson_problem)
