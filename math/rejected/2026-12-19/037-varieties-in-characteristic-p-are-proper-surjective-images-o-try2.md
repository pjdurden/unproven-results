# Varieties in characteristic p are proper surjective images of smooth varieties, isomorphically over a dense open

- Hypothesis: #37 Resolution of singularities in characteristic p ([file](../../hypotheses/037-resolution-of-singularities-in-characteristic-p.md), [Lean](../../formal/H037.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [037-varieties-in-characteristic-p-are-proper-surjective-images-o-try2.lean](037-varieties-in-characteristic-p-are-proper-surjective-images-o-try2.lean)

## Result
Let k be a perfect field of characteristic p > 0 and let X be a variety over k (integral, separated, of finite type). Then there are a smooth integral k-variety Y and a k-morphism f : Y → X with the following properties:
- Y is itself of finite type and separated over k.
- f is proper and surjective.
- f is an isomorphism over a nonempty, hence dense, open set U ⊆ X.

So f is a single proper surjective morphism that is also generically an isomorphism, not just generically finite. This cannot be obtained from de Jong's alterations. In dimension at least 4 it is exactly the open problem. The converse also holds (see `reverse`), so Result is equivalent to the hypothesis.

## How it follows from the hypothesis
1. Apply the hypothesis to X. This gives a smooth integral Y, a proper f with f ≫ sX = sY, and a nonempty open U with `morphismRestrict f U` an isomorphism.
2. An isomorphism of schemes is surjective on points, so the restricted map f⁻¹(U) → U is onto.
3. `morphismRestrict_ι` gives a commuting square. With it, every point of U is f of a point of f⁻¹(U). So U is contained in the image of f.
4. f is proper, so it is universally closed. So f is a closed map and its image is closed.
5. X is integral, so it is irreducible. A nonempty open set in an irreducible space is dense. So the closed image contains the closure of U, which is all of X. So f is surjective.
6. sY = f ≫ sX, and f is proper, so f is of finite type, quasi-compact and separated. Composition preserves these properties, so Y is a variety over k.
7. Converse: forgetting surjectivity and the finiteness conditions on Y gives back the hypothesis.

## Why the hypothesis is needed
Steps 2 to 6 are formal. All the content is in step 1: a proper map from a smooth variety that is an isomorphism over a dense open of X. Without step 1, the best unconditional results fall short in two ways:
- de Jong's alterations give only a generically finite map, not a generic isomorphism.
- Generic smoothness gives a smooth open piece of X, but the inclusion of that piece is not proper.

A morphism that is both proper and generically an isomorphism, with smooth source, is resolution of singularities. In characteristic p it is known only up to dimension 3. Because Result implies the hypothesis back, no proof of Result can avoid the open problem.

```lean
open AlgebraicGeometry CategoryTheory

/-- Every variety over a perfect field of characteristic `p > 0` is the image of a smooth
`k`-variety under a proper surjective `k`-morphism that is an isomorphism over a nonempty
open subset of `X`. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → LocallyOfFiniteType sX → QuasiCompact sX → IsSeparated sX →
      ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X) (U : X.Opens),
        IsIntegral Y ∧ Smooth sY ∧ LocallyOfFiniteType sY ∧ QuasiCompact sY ∧
        IsSeparated sY ∧ f ≫ sX = sY ∧ IsProper f ∧ Surjective f ∧
        (U : Set X).Nonempty ∧ IsIso (morphismRestrict f U)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English matches Result. Y is smooth, integral, of finite type and separated over k. f is a proper, surjective k-morphism and an isomorphism over a nonempty open U. The comments about de Jong and "dimension at least 4" are commentary, not extra claims.
- **From wild:** No. Result is the hypothesis restated with formal additions:
  - Surjectivity comes from the image being closed (f is proper) and containing a dense open set (X is irreducible).
  - Finite type, quasi-compact and separated for Y come from composing with the proper f.
  - The submission's own `reverse` direction shows Result is equivalent to the hypothesis. That makes it a reformulation, not a consequence. It does use the wild part, but trivially: it is the open problem with routine corollaries attached.
- **Novelty:** Known. It is the statement of resolution of singularities in characteristic p. The standard definition of a resolution is a proper birational map. For integral X such a map is automatically surjective, which textbooks treat as routine. Low dimensions are already proved: curves and surfaces, and threefolds over perfect fields by Cossart–Piltant (J. Algebra 2008–09; arithmetic threefolds 2014). So the only open content is dimension ≥ 4, exactly as in the hypothesis. My search found nothing new in the reformulation. It does not deserve to be kept as a separate result.
- **Sources:**
  - [Wikipedia: Resolution of singularities](https://en.wikipedia.org/wiki/Resolution_of_singularities)
  - [Cossart–Piltant, arXiv 1412.0868](https://arxiv.org/pdf/1412.0868)
  - [Piltant, Sing2010 slides](https://lmv.math.cnrs.fr/wp-content/uploads/2011/06/pdf_sing2010_piltant.pdf)
  - [arXiv math/0606530](https://arxiv.org/pdf/math/0606530)
  - [Kyoto conference notes](https://www.kurims.kyoto-u.ac.jp/~kenkyubu/proj08-mori/confkyoto.pdf)
