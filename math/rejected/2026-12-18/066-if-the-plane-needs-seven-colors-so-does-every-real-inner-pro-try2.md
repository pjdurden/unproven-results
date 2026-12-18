# If the plane needs seven colors, so does every real inner product space of dimension at least 2, including 3-space, at every distance

- Hypothesis: #66 The plane needs seven colors ([file](../../hypotheses/066-the-plane-needs-seven-colors.md), [Lean](../../formal/H066.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [066-if-the-plane-needs-seven-colors-so-does-every-real-inner-pro-try2.lean](066-if-the-plane-needs-seven-colors-so-does-every-real-inner-pro-try2.lean)

## Result
Assume every 6-coloring of the plane has two points at distance 1 with the same color. Then:

1. Let E be any real inner product space that contains two orthonormal vectors. This covers ℝⁿ for n ≥ 2 and every infinite-dimensional Hilbert space. For every distance r > 0, every coloring of E with six colors has two points at distance exactly r with the same color.
2. In particular, ordinary 3-space ℝ³ needs at least seven colors: every 6-coloring of ℝ³ has two points at distance 1 with the same color. The best known unconditional lower bound for the chromatic number of 3-space is 6, so this statement is open.

## How it follows from the hypothesis
1. **Orthonormal pairs.** In any real inner product space, if e₀ and e₁ are orthonormal then ‖a e₀ + c e₁‖² = a² + c². This comes from expanding ‖u+v‖² = ‖u‖² + 2⟨u,v⟩ + ‖v‖² and using ⟨e₀,e₁⟩ = 0 (`norm_comb`).
2. **Coordinates on the plane.** Take the standard orthonormal basis of the plane. Every point x satisfies x = a₀(x) B₀ + a₁(x) B₁, where aᵢ(x) are its coordinates in that basis (`plane_decomp`). This basis is orthonormal (`plane_orth`).
3. **Scaled isometric copy.** Fix orthonormal e₀, e₁ in E and r ≥ 0. Define f(x) = r · (a₀(x) e₀ + a₁(x) e₁). The difference x − y and the difference f(x) − f(y) have the same coefficient pattern. By step 1, both have squared norm (a₀(x)−a₀(y))² + (a₁(x)−a₁(y))². So dist(f x, f y) = r · dist(x, y) (`dist_embed_aux`).
4. **Pulling back the coloring.** Given a 6-coloring c of E, the map c ∘ f is a 6-coloring of the plane. The hypothesis gives x, y in the plane with dist x y = 1 and c(f x) = c(f y). By step 3, the points f x and f y in E are at distance r · 1 = r and have the same color.
5. **3-space.** The first two standard basis vectors of ℝ³ are orthonormal, since they are the standard orthonormal basis composed with the injection Fin 2 → Fin 3. Applying step 4 with r = 1 gives the statement for ℝ³.

## Why the hypothesis is needed
The conclusion for ℝ³ says that the chromatic number of 3-space is at least 7. That is open: the known unconditional lower bound is 6. So the conclusion cannot be proved outright with current knowledge, and the only source of the seventh color is the assumed non-6-colorability of the plane. The isometric, rescaled copies of the plane carry that obstruction into every ambient space and every distance.

```lean
/-- If the plane needs seven colors, then so does every real inner product space with an
orthonormal pair (at every distance `r > 0`), and in particular Euclidean 3-space at distance 1. -/
def Result : Prop :=
  (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e : Fin 2 → E),
      Orthonormal ℝ e →
      ∀ r : ℝ, 0 < r → ∀ c : E → Fin 6, ∃ x y : E, dist x y = r ∧ c x = c y) ∧
  (∀ c : EuclideanSpace ℝ (Fin 3) → Fin 6,
      ∃ x y : EuclideanSpace ℝ (Fin 3), dist x y = 1 ∧ c x = c y)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Match.** For a real inner product space, "dimension at least 2" means the same as having an orthonormal pair. That includes infinite-dimensional spaces, and the English says so explicitly. "At every distance" matches `∀ r > 0`, and the ℝ³ statement is the second conjunct. The remark that the known lower bound for 3-space is 6 is context, not an extra claim. The English claims nothing beyond Result.

**From wild.** The hypothesis does the real work in one narrow sense: without it the ℝ³ conclusion (χ(ℝ³) ≥ 7) is open. But it is used only through the routine monotonicity argument. Any space of dimension 2 or more contains an isometric copy of the plane, and the unit-distance relation is unchanged by scaling. So a 6-coloring of E restricts to a 6-coloring of a scaled plane, and the monochromatic pair transfers directly. This is the standard fact that χ(ℝⁿ) is non-decreasing in n, together with scale invariance, applied to the hypothesis as a black box. Result is a trivial consequence of the hypothesis, not a new idea. The proof itself (norm expansion, coordinates, embedding, pulling back the coloring) has no content beyond "a subspace inherits the obstruction." So the hypothesis is used in a trivial way.

**Novelty.** That χ(ℝ²) ≤ χ(ℝ³) ≤ … holds and that scaling does not matter is folklore. Surveys of χ(ℝⁿ) treat it as immediate. The known unconditional bounds of 6 to 15 for χ(ℝ³) are reported by Wikipedia; the 6 comes from a 2000 paper that improved the earlier bound of 5. One correction: the record cites the OpenAI claim as "five colors do not suffice, leaving 6 or 7". That fits the Wikipedia note that OpenAI claims χ(ℝ²) ≥ 6, but I did not verify that claim. My search found nothing on a "monotone chromatic number"; the monotonicity step is standard on its own, so this doesn't affect the verdict.

**Verdict.** Not worth keeping. This is the hypothesis carried through a trivial inclusion.

Sources:
- [Hadwiger–Nelson problem (Wikipedia)](https://en.wikipedia.org/wiki/Hadwiger%E2%80%93Nelson_problem)
- [Paper proving the chromatic number of space is at least 6 (oren.pdf)](https://www.cs.umd.edu/users/gasarch/RLINES/oren.pdf)
- [On the Chromatic Number of ℝⁿ for Small Values of n](https://arxiv.org/pdf/1408.2002)
- [On the chromatic numbers of small-dimensional Euclidean spaces](https://arxiv.org/pdf/1512.03472)
