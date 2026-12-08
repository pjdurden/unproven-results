# K-points are not dense on any scheme that dominates a variety of general type

- Hypothesis: #11 Bombieri-Lang conjecture ([file](../../hypotheses/011-bombieri-lang-conjecture.md), [Lean](../../formal/H011.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [011-k-points-are-not-dense-on-any-scheme-that-dominates-a-variet-try1.lean](011-k-points-are-not-dense-on-any-scheme-that-dominates-a-variet-try1.lean)

## Result
Let K be a number field and X a smooth, proper, integral K-scheme of general type with structure map f. Let Y be any scheme with a morphism g : Y → X whose image is Zariski dense in X. Give Y the K-structure g ≫ f. Then the K-rational points of Y are not Zariski dense in Y.

Y does not need to be smooth, proper, integral or of general type. For example, it can be X × P^1, X × A^n, a blow-up of X, or any variety fibred dominantly over X. Bombieri-Lang only talks about varieties of general type, but under it this kind of arithmetic degeneracy carries upward to everything that dominates such a variety. In particular, Y can have negative Kodaira dimension and still have few rational points.

## How it follows from the hypothesis
1. **Pushing points forward.** Take a K-point of Y, that is, a section s : Spec K → Y with s ≫ g ≫ f = id. Then s ≫ g is a section of f. So g sends the K-rational points of Y into the K-rational points of X (lemma `image_subset`).
2. **Continuity.** g is continuous for the Zariski topology.
3. **Density passes through.** Suppose the K-points of Y were dense in Y. The image of a dense set under a continuous map with dense range is dense, so its image under g would be dense in X (`DenseRange.dense_image`).
4. **Monotonicity.** By step 1 that image lies inside the rational points of X. A superset of a dense set is dense, so the rational points of X would be dense.
5. **Contradiction.** The hypothesis, applied to X, f, smoothness, properness and general type, says the rational points of X are not dense. So the K-points of Y cannot be dense.

For the converse, take Y = X and g = the identity. Its range is everything, so it is dense, and 𝟙 ≫ f = f. This gives back the hypothesis, so Result and Hypothesis are equivalent.

## Why the hypothesis is needed
The conclusion is an arithmetic non-density statement for K-points, and it covers the case Y = X. Nothing in Mathlib, and no purely topological or geometric argument, controls where K-rational points of a positive-dimensional variety lie. The only input that rules out dense K-points on X is the Bombieri-Lang statement itself. The `reverse` theorem shows that Result already contains the full hypothesis, so Result cannot be proved without it.

```lean
open AlgebraicGeometry CategoryTheory

/-- Any scheme `Y` mapping dominantly to a smooth proper variety of general type over a number
field `K` has non-dense `K`-rational points (with `K`-structure induced through the map). -/
def Result : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of K)),
    AlgebraicGeometry.Smooth f → AlgebraicGeometry.IsProper f → IsGeneralType f →
      ∀ (Y : Scheme.{0}) (g : Y ⟶ X), Dense (Set.range (fun y : Y => g y)) →
        ¬ Dense (rationalPoints (g ≫ f))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim matches Result. Y is any scheme, g has Zariski-dense image, Y gets its K-structure from g ≫ f, and the conclusion is that Y's K-points are not dense. The extra remarks (Y could be X × P^1, a blow-up of X, or have negative Kodaira dimension) are consistent with Result and add no stronger claim. One small point: Y has to be nonempty for g to have dense image, and that is automatic.
- **FROM_WILD.** This is NO because Result is just the hypothesis restated. Moving from Hypothesis to Result needs only elementary topology. A K-point of Y maps to a K-point of X, continuous maps with dense range send dense sets to dense sets, and a set containing a dense set is dense. The submission itself proves the converse by taking Y = X and g = id, so the two statements are equivalent. Bombieri–Lang is used here as a black box applied once. No new mathematical content is added, only a wrapper that pulls the statement back along a dominant map.
- **NOVELTY.** This is KNOWN and classical. The fact that degeneracy passes to any variety dominating a variety of general type goes back to Harris and Lang. It is the reason the "Lang dimension" was defined: if X/K has positive Lang dimension, then Lang's conjecture implies X(K) is not Zariski-dense. Abramovich's paper on Lang maps develops this further. A side issue: `IsGeneralType` is an unusual stalk-wise way to encode maximal Kodaira dimension and may not match the standard definition. That does not affect the verdict.
- **Verdict.** Do not keep. It is a trivial reformulation of the hypothesis and is already well known.

Sources:
- [Lang maps and Harris's conjecture (alg-geom/9512015)](https://arxiv.org/pdf/alg-geom/9512015)
- [ar5iv version](https://ar5iv.labs.arxiv.org/html/alg-geom/9512015)
- [Bombieri–Lang conjecture, Wikipedia](https://en.wikipedia.org/wiki/Bombieri%E2%80%93Lang_conjecture)
- [Recent progress on the geometric Bombieri–Lang conjecture (arXiv 2607.02165)](https://arxiv.org/pdf/2607.02165)
