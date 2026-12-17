# Every proper variety in characteristic p is the image of a smooth proper variety under a map that is an isomorphism over a dense open

- Hypothesis: #37 Resolution of singularities in characteristic p ([file](../../hypotheses/037-resolution-of-singularities-in-characteristic-p.md), [Lean](../../formal/H037.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [037-every-proper-variety-in-characteristic-p-is-the-image-of-a-s-try2.lean](037-every-proper-variety-in-characteristic-p-is-the-image-of-a-s-try2.lean)

## Result
Let k be a perfect field of characteristic p > 0 and let X be an integral k-scheme that is proper over k. Then there is an integral k-scheme Y such that:
- Y is smooth over k and proper over k.
- There is a k-morphism f : Y → X that is surjective on points.
- f restricts to an isomorphism over some nonempty open subset of X.

In other words, every complete variety in characteristic p would have a smooth complete birational model that maps onto it. In dimension 4 and higher this is open. If the map only has to be generically finite rather than birational, de Jong's alterations already give a smooth projective Y that maps onto X.

## How it follows from the hypothesis
1. A proper X → Spec k is separated, of finite type and quasi-compact, so X is a variety in the sense of the hypothesis. The hypothesis gives:
   - a smooth integral Y;
   - a k-morphism f with sY = f ≫ sX;
   - f proper;
   - a nonempty open U such that f⁻¹(U) → U is an isomorphism.
2. **Y is proper over k.** sY = f ≫ sX is a composite of two proper morphisms. This step needs f to be proper, not just birational.
3. **Every point of U is in the image of f.** An isomorphism of schemes is surjective on points. For u in U, pick v in f⁻¹(U) over it. The identity `morphismRestrict f U ≫ U.ι = (f⁻¹U).ι ≫ f` shows that f sends the point v of Y to u.
4. **The image of f is closed.** f is proper, so it is universally closed and therefore a closed map. So its range is closed.
5. **f is surjective.** X is integral, so it is irreducible, and the nonempty open U is dense in X. A closed set that contains a dense set is all of X.

## Why the hypothesis is needed
The result uses properness in two essential places. Y is proper over k only because f is proper (step 2). f is surjective only because f is a closed map (steps 4 and 5).

Other known methods do not give this:
- Generic smoothness only gives a smooth open piece of X, and that piece is not proper.
- Alterations give a smooth proper Y, but the map is only generically finite, not an isomorphism over a dense open.

The conclusion itself is known in low dimension: Abhyankar proved it for surfaces and for threefolds in large characteristic, and Cossart and Piltant proved it for all threefolds. From dimension 4 on it is open.

```lean
open AlgebraicGeometry CategoryTheory

/-- Smooth complete birational models of complete varieties in positive characteristic:
every integral `k`-scheme proper over a perfect field `k` of characteristic `p > 0`
receives a surjective `k`-morphism from a smooth, proper, integral `k`-scheme which is an
isomorphism over a nonempty open subset. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → IsProper sX →
      ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X),
        IsIntegral Y ∧ Smooth sY ∧ IsProper sY ∧ f ≫ sX = sY ∧
          Function.Surjective f ∧
          ∃ U : X.Opens, (U : Set X).Nonempty ∧ IsIso (morphismRestrict f U)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim fits Result. X is integral and proper over a perfect field k of characteristic p > 0. Y is integral, smooth and proper over k. f is a k-morphism, surjective on points, and an isomorphism over a nonempty open U. Because X is irreducible, "nonempty" and "dense" mean the same thing here. Universes are fixed (k : Type, Scheme.{0}), which is harmless. The background remarks are accurate, not overclaims: Abhyankar did surfaces and threefolds for p > 5, Cossart–Piltant did all threefolds, the problem is open from dimension 4 on, and de Jong's alterations give only a generically finite map. Result itself says nothing extra.
- **FROM_WILD: NO.** Result is the Hypothesis restricted to proper X, plus two routine consequences.
  - Y is proper over k because it is a composite of proper maps.
  - f is surjective because a proper map has closed image, and that image contains a dense open set.
  - Both are textbook facts. The only real content is the existence of a proper birational resolution, and that comes directly from the Hypothesis. Its proper case is the standard way the conjecture is stated anyway: a complete variety has a smooth complete birational model.
  - The write-up's "Why the hypothesis is needed" section shows that the conclusion is no easier than the open problem. That makes it a restatement of the hypothesis, not a new result that depends on it. Nothing in Result adds new mathematics.
- **NOVELTY: KNOWN.** This is resolution of singularities in characteristic p, the open problem itself, in its usual form for complete varieties. The proof from the Hypothesis to Result is the folklore argument that resolving singularities gives a smooth proper birational model mapping onto X. Search ("resolution of singularities positive characteristic complete variety smooth proper birational model … Cossart Piltant threefolds") found nothing new. It confirmed that the problem is solved in dimension 3 and open from dimension 4 on.
- **Verdict:** not worth keeping. It is a special case and restatement of the hypothesis, wrapped in standard facts about proper maps.

Sources:
- [Cutkosky, resolution of threefolds in char > 5 (arXiv math/0606530)](https://arxiv.org/abs/math/0606530)
- [Piltant, Sing 2010 survey](https://lmv.math.cnrs.fr/wp-content/uploads/2011/06/pdf_sing2010_piltant.pdf)
- [Cossart–Piltant, Resolution of singularities of threefolds in positive characteristic I](https://albergueweb1.uva.es/ecsing/index.php/publicaciones/publicaciones-de-investigacion-4/127-resolution-of-singularities-of-threefolds-in-positive-characteristics-i)
- [Cossart–Piltant, arithmetical threefolds (arXiv 1412.0868)](https://arxiv.org/pdf/1412.0868)
- [Cossart, Kyoto talk](https://www.kurims.kyoto-u.ac.jp/~kenkyubu/proj08-mori/confkyoto.pdf)
- [Wikipedia: Resolution of singularities](https://en.wikipedia.org/wiki/Resolution_of_singularities)
