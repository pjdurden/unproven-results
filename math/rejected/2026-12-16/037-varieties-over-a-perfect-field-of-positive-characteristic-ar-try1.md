# Varieties over a perfect field of positive characteristic are generically smooth

- Hypothesis: #37 Resolution of singularities in characteristic p ([file](../../hypotheses/037-resolution-of-singularities-in-characteristic-p.md), [Lean](../../formal/H037.lean))
- Date: 2026-12-16
- Status: REJECTED
- Lean: [037-varieties-over-a-perfect-field-of-positive-characteristic-ar-try1.lean](037-varieties-over-a-perfect-field-of-positive-characteristic-ar-try1.lean)

## Result
Let `k` be a perfect field of characteristic `p > 0` and let `X` be a variety over `k` (integral, separated, of finite type). Then `X` carries a nonempty open subscheme `U` which is *dense* in `X` and whose structure morphism `U ⟶ Spec k` is **smooth**. Equivalently: the non-smooth locus of a variety over a perfect field of positive characteristic is never everything; it is contained in a proper closed subset, so a general point of `X` is a smooth point.

This is a statement about `X` alone: no auxiliary scheme, no properness, no map from anywhere. It says that pathologies of positive characteristic (inseparability, nowhere-reduced-looking tangent behaviour, Frobenius-twisted singularities) can never infect a *dense* part of a variety over a perfect field.

## How it follows from the hypothesis
1. Apply the hypothesis to `k`, `p` and `X`: we obtain a smooth integral `k`-scheme `Y`, a `k`-morphism `f : Y ⟶ X` with `f ≫ sX = sY`, proper, and an open `U ⊆ X` with `(U : Set X)` nonempty such that the restriction `g := morphismRestrict f U : f ⁻¹ᵁ U ⟶ U` is an isomorphism.
2. The open immersion `(f ⁻¹ᵁ U).ι : f ⁻¹ᵁ U ⟶ Y` composed with the smooth structure morphism `sY` is smooth (open immersions are smooth and smoothness is stable under composition / local at the source). So `f ⁻¹ᵁ U` is a smooth `k`-scheme.
3. The restriction square gives `g ≫ (U.ι ≫ sX) = (f ⁻¹ᵁ U).ι ≫ f ≫ sX`, and `f ≫ sX = sY`, hence `g ≫ (U.ι ≫ sX) = (f ⁻¹ᵁ U).ι ≫ sY`: the isomorphism `g` identifies `U` with `f ⁻¹ᵁ U` **as `k`-schemes**.
4. Inverting `g` (an isomorphism, hence an open immersion) yields `U.ι ≫ sX = inv g ≫ ((f ⁻¹ᵁ U).ι ≫ sY)`, so `U ⟶ Spec k` is smooth by the same composition step applied once more.
5. `X` is integral, so its underlying space is irreducible; a nonempty open subset of an irreducible space meets every nonempty open, i.e. it is dense. Hence `U` is a dense open smooth locus.
6. Properness of `f`, the integrality of `Y`, and `Y` itself are then discarded: the conclusion mentions only `X`.

## Why the hypothesis is needed
Without resolution, generic smoothness in characteristic `p` is exactly the hard point: it amounts to the function field `k(X)` being separably generated over `k`, which is *not* a formal consequence of finite type plus integrality and is not available in Mathlib. In characteristic `0` the analogous statement is cheap (every field extension is separable), and that is precisely why the result is usually stated only over `ℂ`. The hypothesis supplies a smooth model `Y` whose smoothness can be transported across the birational isomorphism, which is the only input used here; everything else in the derivation is formal (composition of smooth morphisms, transport along an isomorphism of `k`-schemes, irreducibility giving density).

Perfectness is genuinely needed and is inherited from the hypothesis, not added for convenience: over an imperfect field there are integral finite-type separated schemes with *empty* smooth locus (a regular curve whose function field is inseparable over the base), so the result is false verbatim for imperfect `k`. Conversely, the result is strictly weaker than the hypothesis (it forgets the proper model), which is why it can be stated without any mention of resolution while still carrying its characteristic-`p` content.

```lean
open AlgebraicGeometry CategoryTheory

/-- Generic smoothness: every variety over a perfect field of positive
characteristic has a dense open subscheme that is smooth over the base field.
Equivalently, the non-smooth locus of such a variety lies in a proper closed
subset, so a general point of the variety is a smooth point. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → LocallyOfFiniteType sX → QuasiCompact sX → IsSeparated sX →
      ∃ U : X.Opens, (U : Set X).Nonempty ∧ Dense (U : Set X) ∧ Smooth (U.ι ≫ sX)
```

## Check report (separate AI call)
Lean proves the result WITHOUT the hypothesis, so it does not come from it
