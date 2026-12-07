# Every variety over a perfect field of characteristic p has a nonempty smooth open subset

- Hypothesis: #37 Resolution of singularities in characteristic p ([file](../../hypotheses/037-resolution-of-singularities-in-characteristic-p.md), [Lean](../../formal/H037.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [037-every-variety-over-a-perfect-field-of-characteristic-p-has-a-try1.lean](037-every-variety-over-a-perfect-field-of-characteristic-p-has-a-try1.lean)

## Result
Let `k` be a perfect field of characteristic `p > 0` and let `X` be a variety over `k`, meaning an integral, separated scheme of finite type over `k`. Then `X` has a nonempty open subscheme `U` that is smooth over `k`. Since `X` is irreducible, `U` is dense, so `X` is generically smooth over `k`.

## How it follows from the hypothesis
1. Apply the hypothesis to `X`. This gives a smooth integral `k`-scheme `Y` with structure map `sY` and a proper birational `k`-morphism `f : Y ⟶ X`, so `f ≫ sX = sY`. Birationality gives a nonempty open `U ⊆ X` such that the restriction `m := morphismRestrict f U : f⁻¹(U) ⟶ U` is an isomorphism.
2. Restricting a morphism commutes with the open inclusions: `m ≫ U.ι = (f⁻¹ U).ι ≫ f`. This, together with `f ≫ sX = sY`, shows that the structure map of `U` factors as `U.ι ≫ sX = m⁻¹ ≫ (f⁻¹ U).ι ≫ sY`.
3. `m⁻¹` is an isomorphism, so it is an open immersion and therefore smooth. The inclusion `(f⁻¹ U).ι` is an open immersion, so it is smooth. `sY` is smooth by step 1.
4. Smooth morphisms are closed under composition, so `U.ι ≫ sX` is smooth. Therefore `U` is a nonempty open subscheme of `X` that is smooth over `k`.

## Why the hypothesis is needed
The result is the generic smoothness theorem for varieties over perfect fields. Mathlib does not contain it. Proving it directly would take the theory of separably generated function fields over perfect fields, the Jacobian criterion and a spreading-out argument from the generic point, none of which Mathlib has in scheme form. Under the hypothesis, the smooth birational model `Y` supplies the smooth open set: the open set on which the resolution is an isomorphism inherits smoothness from `Y`. The proof uses the hypothesis only through this transfer.

```lean
open AlgebraicGeometry CategoryTheory

/-- Generic smoothness: every variety over a perfect field of characteristic `p > 0`
contains a nonempty open subscheme that is smooth over the base field. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → LocallyOfFiniteType sX → QuasiCompact sX → IsSeparated sX →
      ∃ U : X.Opens, (U : Set X).Nonempty ∧ Smooth (U.ι ≫ sX)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English statement matches Result. Both say that a variety over a perfect field of characteristic p > 0 (integral, separated, finite type) has a nonempty open subscheme that is smooth over k. The added remark that U is dense is automatic for an irreducible X and doesn't claim anything extra.

The hypothesis isn't doing real work here. Result is the classical generic smoothness theorem for reduced schemes of finite type over a perfect field. It is in standard references: Hartshorne II.8.16 and III.10.5 cover the algebraically closed case, and Stacks Project Lemma 33.25.8 says the smooth locus is a dense open. That proof only uses that the local rings at generic points are fields and that geometric reducedness holds over a perfect field. Resolution of singularities is far stronger than needed, and its only use is to pass smoothness from Y to the open set where f is an isomorphism. Every birational model of a variety already contains an open set isomorphic to a dense open of the variety, and that holds with or without resolution. The open problem in dimension ≥ 4 isn't touched.

The "Why the hypothesis is needed" section only says Mathlib doesn't have generic smoothness yet. That is a missing library result, not a mathematical dependence, so this gives no evidence about the wild hypothesis. Not worth keeping.

Search: "generic smoothness variety over perfect field nonempty smooth open subset".

Sources:
- [Stacks Project, Tag 04QM](https://stacks.math.columbia.edu/tag/04QM)
- [Stacks Project, Tag 0B8X](https://stacks.math.columbia.edu/tag/0B8X)
- [Wikipedia: Smooth scheme](https://en.wikipedia.org/wiki/Smooth_scheme) ("Every variety over a perfect field is generically smooth")
