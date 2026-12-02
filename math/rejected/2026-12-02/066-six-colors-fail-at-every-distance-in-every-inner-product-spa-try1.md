# Six colors fail at every distance in every inner product space of dimension at least two

- Hypothesis: #66 The plane needs seven colors ([file](../../hypotheses/066-the-plane-needs-seven-colors.md), [Lean](../../formal/H066.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [066-six-colors-fail-at-every-distance-in-every-inner-product-spa-try1.lean](066-six-colors-fail-at-every-distance-in-every-inner-product-spa-try1.lean)

## Result
Let E be any real inner product space, finite or infinite dimensional, that contains two perpendicular unit vectors. Then for every distance r > 0, every coloring of E with six colors has two points at distance exactly r with the same color.

For example, every 6-coloring of ℝ³ has a monochromatic pair at distance √2. Every 6-coloring of an infinite-dimensional Hilbert space has a monochromatic pair at distance 10⁻⁹. The best proven lower bound for the chromatic number of ℝ³ is 6, so the ℝ³ case is also open.

## How it follows from the hypothesis
1. **Lemma `norm_comb_sq`.** Let u and v be perpendicular unit vectors. Then ‖a u + b v‖² = a² + b². To see this, expand ‖x+y‖² = ‖x‖² + 2⟨x,y⟩ + ‖y‖², pull out the scalars using homogeneity, and use ⟨u,v⟩ = 0.
2. **Pull the coloring back to the plane.** Take E, u, v, r > 0 and a coloring c : E → Fin 6. Define φ(p) = r(p₀ u + p₁ v) for p in the plane. Then c ∘ φ is a 6-coloring of the plane. The Hypothesis gives points x, y in the plane with dist x y = 1 and c(φ x) = c(φ y).
3. **The pair is at distance 1 in the plane.** By the Euclidean distance formula, (x₀ − y₀)² + (x₁ − y₁)² = 1.
4. **Write out the difference of the images.** By linearity, φ x − φ y = r((x₀ − y₀)u + (x₁ − y₁)v).
5. **Compute the distance in E.** By step 1, the norm of (x₀ − y₀)u + (x₁ − y₁)v is √1 = 1. So dist(φ x, φ y) = |r| · 1 = r.
6. **Conclude.** The points φ x and φ y have the same color and are at distance r.

## Why the hypothesis is needed
Take E to be the plane with its standard orthonormal basis and take r = 1. Then the Result is exactly the Hypothesis, so the two statements are equivalent. Proving the Result without the Hypothesis would show that the plane's chromatic number is at least 7. That is the open Hadwiger–Nelson problem. The ℝ³ case alone is also beyond current knowledge.

The Hypothesis is the only reason the whole family of statements holds, across every dimension at least 2 and every distance. The transfer step carries no Hadwiger–Nelson content: it only rescales and uses the isometric copy of the plane spanned by two perpendicular unit vectors.

```lean
/-- In every real inner product space containing two perpendicular unit vectors,
every 6-coloring has, at every positive distance r, two points at distance r
with the same color. -/
def Result : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E),
    ‖u‖ = 1 → ‖v‖ = 1 → @inner ℝ E _ u v = 0 →
    ∀ r : ℝ, 0 < r → ∀ c : E → Fin 6, ∃ x y : E, dist x y = r ∧ c x = c y
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The Result says: for every real inner product space E with two perpendicular unit vectors, every r > 0 and every c : E → Fin 6, there is a monochromatic pair at distance r. Having two perpendicular unit vectors is the same as having dimension at least 2, so the English title and body say exactly what the Result says. The side remarks are accurate. The best lower bound for χ(ℝ³) is 6, from Nechushtan (2002). Applying the Result to ℝ³ gives χ(ℝ³) ≥ 7, which is not known.
- **FROM_WILD: NO.** The hypothesis is used in a trivial way, and the Result is just a restatement of it. The note admits this: with E = ℝ² and r = 1 the Result is exactly the Hypothesis, so the two are equivalent. The proof only pulls the coloring back to the plane, using the fact that u and v span a copy of the plane with the same distances, then rescales by r. All the Hadwiger–Nelson content comes straight from the hypothesis. The "new" generality is two standard facts used in every write-up of the problem: the chromatic number does not depend on the chosen distance, and χ(ℝⁿ) ≥ χ(ℝ²) because ℝⁿ contains a copy of the plane. Nothing new depends on the hypothesis. This is a dressed-up restatement and not worth keeping.
- **NOVELTY: KNOWN.** Both transfer facts are folklore. Cherkashin et al. (arXiv 2208.02230) state the dimension monotonicity χ(ℝⁿ) ≤ χ(ℝⁿ⁺ᵏ). The search didn't turn up a source that states scale invariance; it follows from a one-line rescaling argument. One small error in the source material: the plane's current lower bound is 5 (de Grey 2018), not 4, but that has no effect on this verdict.
- **Search:** "chromatic number of space R^n at least chromatic number of plane, scale invariant, Hadwiger-Nelson lower bound R^3 is 6".
- **Sources:** [Hadwiger–Nelson problem (Wikipedia)](https://en.wikipedia.org/wiki/Hadwiger%E2%80%93Nelson_problem), [Cherkashin et al., chromatic numbers of 3-dimensional slices](https://arxiv.org/pdf/2208.02230), [Radoičić–Tóth note, citing Nechushtan's bound](https://www.cs.bme.hu/~geza/chromatic.pdf), [Nechushtan note](https://www.cs.umd.edu/users/gasarch/RLINES/oren.pdf), [Coulson](https://www.cs.umd.edu/users/gasarch/RLINES/coulson2.pdf)
