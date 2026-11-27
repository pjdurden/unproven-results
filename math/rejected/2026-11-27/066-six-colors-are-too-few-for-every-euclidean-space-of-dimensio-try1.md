# Six colors are too few for every Euclidean space of dimension at least 2, at every distance

- Hypothesis: #66 The plane needs seven colors ([file](../../hypotheses/066-the-plane-needs-seven-colors.md), [Lean](../../formal/H066.lean))
- Date: 2026-11-27
- Status: REJECTED
- Lean: [066-six-colors-are-too-few-for-every-euclidean-space-of-dimensio-try1.lean](066-six-colors-are-too-few-for-every-euclidean-space-of-dimensio-try1.lean)

## Result

Take any finite-dimensional real inner product space E of dimension at least 2 (for example ℝ³ or ℝⁿ), any distance r > 0, and any coloring of E with six colors. Then some two points of E at distance exactly r have the same color.

For ℝ³, the best proven lower bound on the number of colors is 6, so this says ℝ³ also needs at least seven colors. That question is open.

## How it follows from the hypothesis

1. **The dimension and the vectors.** Because dim E ≥ 2, the standard orthonormal basis of E has two different vectors u = b₀ and v = b₁. They satisfy ‖u‖ = ‖v‖ = 1 and ⟪u, v⟫ = 0.
2. **A norm formula (lemma `key`).** For orthonormal u and v, ‖a·u + b·v‖ = √(a² + b²). This follows from ‖x + y‖² = ‖x‖² + 2⟪x, y⟫ + ‖y‖² and the orthonormality relations.
3. **The scaled embedding.** Define F : Plane → E by F(p) = (r·p₀)·u + (r·p₁)·v. Then F(p) − F(q) = (r(p₀ − q₀))·u + (r(p₁ − q₁))·v.
4. **Pulling the coloring back.** Given a coloring c of E with six colors, c ∘ F is a six-coloring of the plane. The hypothesis gives plane points x and y with dist x y = 1 and c(F x) = c(F y).
5. **Computing the distance.** By the Euclidean distance formula, dist x y = 1 gives (x₀−y₀)² + (x₁−y₁)² = 1. Then by step 2, ‖F x − F y‖ = √(r²·((x₀−y₀)² + (x₁−y₁)²)) = √(r²) = r. So F x and F y have the same color and are at distance exactly r.

## Why the hypothesis is needed

The Result implies the Hypothesis: take E to be the plane and r = 1. This converse is proved below as `reverse`, so the two statements are equivalent. Proving the Result without the hypothesis would therefore settle the open case of the Hadwiger–Nelson problem. Even the special case of ℝ³ with six colors is open, since the best known lower bound for ℝ³ is 6.

```lean
/-- Every finite-dimensional real inner product space of dimension at least 2,
colored with six colors, contains two points of the same color at any prescribed
distance `r > 0`. -/
def Result : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    2 ≤ Module.finrank ℝ E →
    ∀ r : ℝ, 0 < r → ∀ c : E → Fin 6, ∃ x y : E, dist x y = r ∧ c x = c y
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English headline, "six colors are too few for every Euclidean space of dimension ≥ 2, at every distance", says exactly what `Result` says: every finite-dimensional real inner product space of dimension at least 2, every r > 0, every 6-coloring. The background remarks are correct: 6 is the best proven lower bound for ℝ³ (Nechushtan 2002), and the ℝ³ case with six colors is open.
- **From_wild.** `Result` is just the Hypothesis restated. The derivation does two standard things: it embeds the plane isometrically into any E with dim ≥ 2, and it rescales distances by r. This uses only the standard facts that χ(ℝⁿ) doesn't decrease as the dimension grows and that the unit-distance graph doesn't change under scaling. The Hypothesis is used once, on the pulled-back coloring c∘F, with nothing else added. The write-up itself proves the converse (`reverse`), so the two statements are equivalent. The only content is the open Hadwiger–Nelson question χ(ℝ²) ≥ 7. The "ℝ³ needs 7 colors" consequence is just the general fact χ(ℝ³) ≥ χ(ℝ²) applied to an assumed χ(ℝ²) ≥ 7. Under the rules, a restatement or equivalent reformulation gets NO.
- **Novelty.** Both facts are textbook. Distance-invariance is the reason the problem can be stated with "unit" distance at all. Monotonicity in dimension comes from the plane sitting inside higher spaces, and it is used throughout this literature, for example by Raiskii (χ(Eⁿ) ≥ n+2) and Nechushtan (χ(ℝ³) ≥ 6).
- **Side issues, not counted in the verdict.** The Hypothesis's status line says "OpenAI claims a proof that five colors do not suffice". I did not check that claim, and as written it reads oddly. The lower bound χ(ℝ²) ≥ 5 is known from de Grey (2018). Separately, one search result gives the plane's lower bound as 4, which is out of date.
- **Search:** "chromatic number of space R^3 lower bound 6 Nechushtan monotone dimension chromatic number of the plane".
- **Sources:** [Nechushtan, On the space chromatic number](https://www.cs.umd.edu/users/gasarch/RLINES/oren.pdf); [Exoo, ℝ³ bounds 6 ≤ χ ≤ 15](https://www.cs.umd.edu/users/gasarch/RLINES/exoo2.pdf); [Chromatic numbers of 3-dimensional slices](https://arxiv.org/pdf/2208.02230); [Ordinary and measurable colorings of Euclidean three-space](https://arxiv.org/pdf/2610.18907); [Chromatic number of ℝⁿ survey](https://www.cs.umd.edu/users/gasarch/TOPICS/ERT/chromRnshort.pdf); [Hadwiger–Nelson problem](https://en.wikipedia.org/wiki/Hadwiger%E2%80%93Nelson_problem).
