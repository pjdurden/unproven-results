# Every variety over a perfect field of characteristic p is the surjective image of a smooth variety under a proper birational map

- Hypothesis: #37 Resolution of singularities in characteristic p ([file](../../hypotheses/037-resolution-of-singularities-in-characteristic-p.md), [Lean](../../formal/H037.lean))
- Date: 2026-11-28
- Status: REJECTED
- Lean: [037-every-variety-over-a-perfect-field-of-characteristic-p-is-th-try1.lean](037-every-variety-over-a-perfect-field-of-characteristic-p-is-th-try1.lean)

## Result
Let k be a perfect field of characteristic p > 0. Let X be a variety over k, meaning an integral, separated k-scheme of finite type. Then there is a smooth integral k-scheme Y and a k-morphism f : Y → X with these properties:
- f is proper.
- f is an isomorphism over some nonempty open subset of X.
- f is surjective on points. So every point of X, including each singular point, is the image of a point of a smooth variety under a proper map that changes nothing over a dense open set.

## How it follows from the hypothesis
1. Apply the hypothesis to X. This gives a smooth integral Y, a proper f : Y → X over k, and a nonempty open U ⊆ X such that the restriction f⁻¹(U) → U is an isomorphism.
2. That restriction is an isomorphism, so it is surjective on points. For x ∈ U, pick z in f⁻¹(U) that maps to x. The identity `(f ∣_ U) ≫ U.ι = (f⁻¹ᵁ U).ι ≫ f` shows that f sends the image of z in Y to x. So U ⊆ range(f).
3. f is proper, so it is universally closed, so its underlying map is closed. Therefore range(f) is closed in X.
4. X is integral, so its underlying space is irreducible. The nonempty open set U is therefore dense, and so is the larger set range(f).
5. A set that is both closed and dense is the whole space. So range(f) = X, and f is surjective.

## Why the hypothesis is needed
The result says that every variety over a perfect field of characteristic p, in every dimension, has a smooth model that maps onto it by a proper map which is an isomorphism over a dense open set. This contains the existence of a proper birational resolution, which is open in dimension 4 and higher. Known unconditional tools fall short. Generic smoothness gives a smooth open piece of X, but that map is not proper. De Jong's alterations give proper surjections from smooth varieties, but those maps are only generically finite, not birational. The proof above only adds surjectivity, using topology, to the morphism the hypothesis provides.

```lean
open AlgebraicGeometry CategoryTheory

/-- Every variety over a perfect field of characteristic `p` is the image of a
smooth integral variety under a proper surjective morphism that is an
isomorphism over a nonempty open subset. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → LocallyOfFiniteType sX → QuasiCompact sX → IsSeparated sX →
      ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X),
        IsIntegral Y ∧ Smooth sY ∧ f ≫ sX = sY ∧ IsProper f ∧
          AlgebraicGeometry.Surjective f ∧ IsBirationalMorphism f
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English claim fits the Lean `Result`. Both cover a perfect field of characteristic p > 0, an integral separated X of finite type (locally of finite type plus quasi-compact), a smooth integral Y over k, and a k-morphism f that is proper, surjective, and an isomorphism over a nonempty open subset. The claim adds nothing beyond what `Result` says.
- **From wild:** `Result` is just `Hypothesis` with one extra conclusion, `Surjective f`. That extra part is standard: a proper map is closed, and a dominant map into an irreducible space has a dense image, so its image is the whole space. All of the real content is the hypothesis itself, which is the open problem of resolution of singularities in characteristic p. The hypothesis is used, but only to restate it with a routine add-on. It is a restatement, not a consequence, so the answer is NO. This is not worth keeping.
- **Novelty:** The surjectivity step is textbook (for example, Hartshorne or the Stacks Project on proper dominant morphisms). The search confirmed the background:
  - Cossart–Piltant settled dimension ≤ 3 in all characteristics.
  - Dimension ≥ 4 is still open. The main obstacle is the lack of maximal-contact hypersurfaces in characteristic p.
  - Nothing new appears in the claimed corollary.
- **Minor caveat:** Over a perfect field, "regular" and "smooth" are the same, so the hypothesis's focus on perfect fields is fine. That does not change the verdict.
- **Search:** "resolution of singularities positive characteristic proper birational surjective smooth variety dimension 3 Cossart Piltant open dimension 4".

Sources:
- [Cossart–Piltant, Resolution of singularities of arithmetical threefolds (arXiv 1412.0868)](https://arxiv.org/pdf/1412.0868)
- [Cutkosky, resolution of threefolds in char > 5 (arXiv math/0606530)](https://arxiv.org/abs/math/0606530)
- [Wikipedia: Local uniformization](https://en.wikipedia.org/wiki/Local_uniformization)
- [Wikipedia: Resolution of singularities](https://en.wikipedia.org/wiki/Resolution_of_singularities)
