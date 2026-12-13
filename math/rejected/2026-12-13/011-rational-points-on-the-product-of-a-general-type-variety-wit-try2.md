# Rational points on the product of a general type variety with any nonempty K-scheme are not Zariski dense

- Hypothesis: #11 Bombieri-Lang conjecture ([file](../../hypotheses/011-bombieri-lang-conjecture.md), [Lean](../../formal/H011.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [011-rational-points-on-the-product-of-a-general-type-variety-wit-try2.lean](011-rational-points-on-the-product-of-a-general-type-variety-wit-try2.lean)

## Result

Let K be a number field. Let X be a smooth, proper, integral K-scheme of general type, with structure map `f : X → Spec K`. Let Z be any nonempty K-scheme, for example projective space, an abelian variety or affine space. Then the K-rational points of the fibre product `X ×_K Z` are not Zariski dense in `X ×_K Z`.

Here a "K-rational point of `X ×_K Z`" means a section of the composite structure map `X ×_K Z → X → Spec K`.

## How it follows from the hypothesis

1. Fix a point z of Z. A field has only one prime ideal, (0), so Spec K has exactly one point. Therefore every point x of X satisfies f(x) = g(z).
2. Mathlib's `Scheme.Pullback.exists_preimage_pullback` says that two points agreeing over the base come from a point of the fibre product. By step 1, every x in X is the image of some point of `X ×_K Z` under the first projection. So the first projection is surjective on points.
3. The first projection is continuous for the Zariski topology.
4. A continuous map sends the closure of a set into the closure of its image. Let R be the set of rational points of `X ×_K Z`, and suppose R is dense. Then its closure is the whole space. By surjectivity, the closure of pr₁(R) is all of X.
5. Composing a section s of `X ×_K Z → Spec K` with the first projection gives a section of f, which is a K-rational point of X. So pr₁(R) lies inside X(K). By step 4, X(K) is then dense in X.
6. This contradicts the Bombieri-Lang hypothesis for X.

## Why the hypothesis is needed

`X ×_K Z` is usually not of general type. For example, X × P¹ has Kodaira dimension minus infinity, so the hypothesis cannot be applied to the product directly. The result extends non-density to a large class of varieties that are not of general type: anything of the form X ×_K Z with X of general type and Z nonempty.

Without Bombieri-Lang, nothing is known in this generality. Take a smooth proper surface X of general type whose rational points are not known to be non-dense. Then showing that X × P^n has non-dense rational points is as hard as the open conjecture for X.

```lean
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- For a smooth proper integral variety `X` of general type over a number field `K` and any
nonempty `K`-scheme `Z`, the `K`-rational points of `X ×_K Z` are not Zariski dense. -/
def Result : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of K)),
    AlgebraicGeometry.Smooth f → AlgebraicGeometry.IsProper f → IsGeneralType f →
    ∀ (Z : Scheme.{0}) (g : Z ⟶ Spec (CommRingCat.of K)), Nonempty Z →
      ¬ Dense (rationalPoints (pullback.fst f g ≫ f))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Match.** The English matches the Lean Result. Both say: K is a number field, X is smooth, proper, integral and of general type, Z is any nonempty K-scheme, and the rational points of X ×_K Z (sections of the composite map pr₁ ≫ f) are not Zariski dense. The English claims nothing beyond that. The commentary does overstate things in one place: the line "Without Bombieri-Lang, nothing is known in this generality" is rhetoric. It is true only because the statement is equivalent to the conjecture for X.

**From the wild part.** No. The hypothesis is used in a trivial, instantiated way. The argument is formal topology. The first projection X ×_K Z → X is continuous and surjective. Any rational point of the product projects to a rational point of X. So if the product's rational points were dense, X(K) would be dense in X. All of the depth sits in the hypothesis applied to X itself; nothing new is concluded about X. The Result is just "Bombieri-Lang for X" pulled back along a surjection, which makes it a dressed-up restatement or special case. Calling X × Z a "large class of varieties not of general type" is decoration: non-density on X × Z is equivalent to non-density on X whenever Z(K) is dense, and is weaker otherwise. Mathematicians treat this as the standard, routine fact that non-density pulls back along a surjective map to X.

**Novelty.** I ran one search and found no paper that states this exact corollary. That fits a well-known one-line folklore fact (a dense set has a dense image under a continuous surjection) that nobody writes up. I'm calling it KNOWN in substance rather than NOT FOUND.

Sources:
- [Bombieri–Lang conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Bombieri%E2%80%93Lang_conjecture)
- [Bresciani, arXiv 2012.15765](https://www.arxiv.org/abs/2012.15765)
- [Poonen, QQ.pdf](https://math.berkeley.edu/~poonen/papers/QQ.pdf)
- [Correlation for Surfaces of General Type, alg-geom/9507015](https://arxiv.org/pdf/alg-geom/9507015)
- [Arithmetic Quotients of the Complex Ball and a Conjecture of Lang, arXiv 1401.1628](https://arxiv.org/pdf/1401.1628)
