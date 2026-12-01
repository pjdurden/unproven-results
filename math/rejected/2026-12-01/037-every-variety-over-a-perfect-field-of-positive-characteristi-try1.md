# Every variety over a perfect field of positive characteristic has a nonempty open subscheme that is smooth over the field

- Hypothesis: #37 Resolution of singularities in characteristic p ([file](../../hypotheses/037-resolution-of-singularities-in-characteristic-p.md), [Lean](../../formal/H037.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [037-every-variety-over-a-perfect-field-of-positive-characteristi-try1.lean](037-every-variety-over-a-perfect-field-of-positive-characteristi-try1.lean)

## Result
Let k be a perfect field of characteristic p > 0. Let X be an integral, separated scheme of finite type over k. Then X contains a nonempty open subscheme U whose structure morphism U → Spec k is smooth. Because X is irreducible, this U is dense. So every such variety is generically smooth over k.

## How it follows from the hypothesis
1. Apply the hypothesis to X. This gives a smooth integral k-scheme Y with structure map sY, and a proper morphism f : Y → X with f ≫ sX = sY. It also gives a nonempty open U ⊆ X such that the restriction f⁻¹(U) → U is an isomorphism.
2. The restriction morphism fits into the square (f⁻¹(U) → U) ≫ (U ↪ X) = (f⁻¹(U) ↪ Y) ≫ f (`morphismRestrict_ι`). Invert the isomorphism and use f ≫ sX = sY. The structure map of U then factors as U.ι ≫ sX = (inverse of the restriction) ≫ (f⁻¹(U) ↪ Y) ≫ sY.
3. The inclusion f⁻¹(U) ↪ Y is an open immersion, so it is smooth. Composing it with the smooth map sY gives a smooth map, since smoothness is stable under composition.
4. The inverse of an isomorphism is an open immersion, so it is smooth. Composing once more shows that U → Spec k is smooth. U is nonempty, which finishes the proof.

## Why the hypothesis is needed
The Result is generic smoothness for varieties over perfect fields of characteristic p. Proving it directly needs three things: the function field is separably generated over a perfect field, the Jacobian criterion, and the fact that the smooth locus is open. Mathlib has none of these for schemes. The hypothesis supplies a smooth model Y that agrees with X over a nonempty open set. After that, smoothness passes from Y to that open set of X using only formal facts: open immersions and isomorphisms are smooth, and smooth maps compose.

```lean
open AlgebraicGeometry CategoryTheory

/-- Generic smoothness: every variety over a perfect field of characteristic
`p > 0` has a nonempty open subscheme that is smooth over the field. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → LocallyOfFiniteType sX → QuasiCompact sX → IsSeparated sX →
      ∃ U : X.Opens, (U : Set X).Nonempty ∧ Smooth (U.ι ≫ sX)
```

## Check report (separate AI call)
Lean proves the result WITHOUT the hypothesis, so it does not come from it
