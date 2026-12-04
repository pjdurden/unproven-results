# A sky dipole in α gives the same positive front-back power along every set of perpendicular axes

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [031-a-sky-dipole-in-gives-the-same-positive-front-back-power-alo-try2.lean](031-a-sky-dipole-in-gives-the-same-positive-front-back-power-alo-try2.lean)

## Result

Pick any three mutually perpendicular lines of sight u₁, u₂, u₃. On each axis, take the value of α looking forward and subtract the value looking the opposite way. Square the three differences and add them. The Result says this sum is the same strictly positive number P for every such triad, however the triad is rotated on the sky.

This has two consequences:
1. **The dipole strength does not depend on which axes you choose.** Six measurements along any perpendicular triad give the same number, P = 4α₀²A².
2. **No set of perpendicular axes can miss the variation.** Because P > 0, no orientation of the triad gives zero front-back difference on all three axes at once. A survey along a single axis misses the dipole if that axis lies on the great circle perpendicular to the dipole axis. A perpendicular triad cannot miss it.

The statement uses only α, which is dimensionless. It does not matter whether the variation is attributed to e, c or ħ.

## How it follows from the hypothesis

1. **The frame's columns are also orthonormal.** The rows uᵢ of the 3×3 matrix U are orthonormal, so U Uᵀ = 1. For square matrices this forces Uᵀ U = 1, so Σᵢ uᵢₖ uᵢₗ = δₖₗ.
2. **Parseval's identity for the frame.** From step 1, Σᵢ (uᵢ·d)² = d·d for any vector d. This is one `linear_combination` of the six column identities, with weights dₖdₗ.
3. **All six directions are unit vectors.** Each uᵢ is a unit vector, and so is −uᵢ, because dot(−x, −x) = dot(x, x). So the hypothesis applies in all six directions.
4. **The difference on each axis.** By the dipole law, α(uᵢ) − α(−uᵢ) = 2α₀A(uᵢ·d). Its square is 4α₀²A²(uᵢ·d)².
5. **The sum.** Adding over i and using step 2 with |d| = 1 gives 4α₀²A². This value is the same for every frame.
6. **Positivity.** α₀ > 0 and A ≠ 0 give 4α₀²A² > 0.

## Why the hypothesis is needed

If α is the same in every direction, every front-back difference is zero, so the sum is 0 for every frame. Then the positive constant P that the Result requires cannot exist. `needs` proves this using the standard coordinate frame.

Two features of the hypothesis make P positive and the same for every frame. A ≠ 0 makes it positive. The fact that α depends on direction only through n·d, with |d| = 1, makes it frame-independent. A variation of α that is not a dipole would generally give a sum that changes with the frame.

```lean
/-- `u` is an orthonormal triad of sight lines: three mutually perpendicular unit
directions on the sky. -/
def OrthoFrame (u : Fin 3 → Fin 3 → ℝ) : Prop :=
  ∀ i j, dot (u i) (u j) = if i = j then 1 else 0

/-- Along every orthonormal triad of sight lines, the sum over the three axes of the
squared front-back difference of α is one and the same strictly positive number. -/
def Result (w : World) : Prop :=
  ∃ P : ℝ, 0 < P ∧ ∀ u : Fin 3 → Fin 3 → ℝ, OrthoFrame u →
    ∑ i, (w.alpha (u i) - w.alpha (-(u i))) ^ 2 = P
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The headline and Result section say what `Result` says: for any orthonormal triad, the sum of the squared front-minus-back differences in α is the same number P, and P > 0. Consequence 2 ("no triad can miss the variation") is just P > 0 restated. The formula P = 4α₀²A² comes from the derivation and is not part of `Result`, but it is correct. The prose also adds that "a variation that is not a dipole would generally give a sum that changes with the frame." That is informal commentary and not formalized, but it is not presented as part of the Result. These extras are small, so I accept the match.
- **From the wild part: no.** The Result is a fact about any function of the form f(n) = α₀(1 + A n·d):
  - On each axis, the antisymmetric part f(u) − f(−u) = 2α₀A(u·d).
  - Summing (u_i·d)² over an orthonormal frame gives |d|² = 1. This is Parseval's identity, a standard fact of linear algebra.
  - So the content is just "the power in a pure ℓ=1 pattern does not depend on rotation." That is textbook harmonic analysis: C_ℓ is rotation-invariant, and for ℓ = 1 the dipole components add in quadrature.

  The physics claim that α actually varies on the sky (Webb et al.) does no work. The hypothesis only supplies the dipole functional form, and the conclusion is a mathematical property of that form. Any dipole field would give the same theorem: the CMB kinematic dipole, a number-count dipole, a temperature dipole. The fact that α is dimensionless, so it doesn't matter whether e, c or ħ varies, is also unused decoration. In short, the theorem says a dipole behaves like a dipole.
- **Novelty: known.** Rotation invariance of C_1, and the fact that it equals the sum of squares of the dipole components, is standard in CMB and dipole analyses. I found no paper stating it specifically for α, but that is because it is too elementary to publish, not because it is new. Search: "dipole amplitude rotationally invariant sum of squares orthonormal axes angular power spectrum C_1 fine-structure constant dipole". Sources:
  - [Effects of observer peculiar motion… (arXiv:2007.02292)](https://arxiv.org/pdf/2007.02292) uses C_ℓ rotation invariance: √C₁ = √(ΣD₁ₘ²)/√3.
  - [Dipoles in the Sky (arXiv:1205.6476)](https://arxiv.org/pdf/1205.6476) gives the relation between C₁ and the dipole amplitude.
  - [Multipole invariants and non-Gaussianity (astro-ph/0407081)](https://ar5iv.arxiv.org/html/astro-ph/0407081) covers rotation-invariant multipole quantities.
- **Verdict: discard.** The theorem is correct, but it is a trivial consequence of the functional form chosen in the model. It says nothing that depends on α actually varying.
