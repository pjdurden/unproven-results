# Over a number field, no variety with Zariski-dense rational points maps dominantly onto a variety of general type

- Hypothesis: #11 Bombieri-Lang conjecture ([file](../../hypotheses/011-bombieri-lang-conjecture.md), [Lean](../../formal/H011.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [011-over-a-number-field-no-variety-with-zariski-dense-rational-p-try1.lean](011-over-a-number-field-no-variety-with-zariski-dense-rational-p-try1.lean)

## Result
Let K be a number field and let X be a smooth, proper, integral K-scheme of general type (in the sense of the frozen definition). Let Y be any K-scheme whose K-rational points are Zariski dense in Y, and let g : Y → X be a morphism of K-schemes. Then g is not dominant: its image is not dense in X.

So K-schemes with dense rational points cannot dominate a variety of general type. Examples of such schemes are projective spaces, rational varieties, and abelian varieties whose rational points are dense. Taking Y = X and g the identity gives back the hypothesis, so the Result is equivalent to it. The file proves both directions.

## How it follows from the hypothesis
1. If s : Spec K → Y is a section of the structure map e, then s ≫ g is a section of f, because (s ≫ g) ≫ f = s ≫ e = 1. Also (s ≫ g)(p) = g(s(p)). So g maps the rational points of Y into the rational points of X (lemma `image_subset`).
2. The map g is continuous on the underlying spaces. If its range is dense and S is dense in Y, then g(S) is dense in X. The reason: g(closure S) ⊆ closure g(S), so range g ⊆ closure g(S), and taking closures gives closure g(S) = X (lemma `dense_image_of_denseRange`).
3. Suppose g were dominant. Applying step 2 to the dense set of rational points of Y shows that their image is dense. By step 1, the rational points of X contain this image, so they are dense too. That contradicts the hypothesis applied to X.
4. Converse: put Y = X, e = f and g = the identity. Its range is all of X, which is dense, so the Result gives that the rational points of X are not dense.

## Why the hypothesis is needed
Without the hypothesis, the Result's conclusion fails if the rational points of X are dense, as long as some Y with dense rational points dominates X. The identity map X → X is one such case. So proving the Result outright would rule out dense rational points on every smooth proper variety of general type over a number field. By the converse, that is exactly the Bombieri-Lang statement, which is open.

```lean
open AlgebraicGeometry CategoryTheory

/-- No `K`-scheme with Zariski dense `K`-points dominates a variety of general type over a
number field `K`. -/
def Result : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X Y : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of K)) (e : Y ⟶ Spec (CommRingCat.of K)) (g : Y ⟶ X),
    g ≫ f = e → AlgebraicGeometry.Smooth f → AlgebraicGeometry.IsProper f →
      IsGeneralType f → Dense (rationalPoints e) →
        ¬ Dense (Set.range (fun y : Y => g y))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Not worth keeping. The Result says the same thing as the hypothesis in different words.

- **Match.** The English claim matches the Lean `Result`. Both say: if Y is a K-scheme whose rational points are dense in Y, and g : Y → X is a morphism over K, then g cannot have dense image when X is smooth, proper, integral and of general type. Y is not assumed integral in either version, and the English doesn't claim anything extra. The claim that the two statements are equivalent is accurate, because putting Y = X and g = the identity gives the hypothesis back.
- **From the wild part.** The proof uses only point-set topology. A morphism over K sends rational points to rational points, and a dominant continuous map sends a dense set to a dense set. So the Result adds no mathematical content of its own. The submission says itself that the converse holds, which makes the Result equivalent to the hypothesis. The hypothesis is the only input, and it is used in a trivial way.
- **Novelty.** This is a standard textbook consequence of Bombieri–Lang. It is the same observation that makes non-density pass upward to any variety that dominates a variety of general type. It is stated explicitly in Abramovich's note on Lang maps and Harris's conjecture, and it is part of the background to Harris's "Lang dimension" and Campana's theory of special varieties. Search used: "Bombieri-Lang conjecture implies variety with dense rational points cannot dominate variety of general type".
- **Sources:**
  - [Lang maps and Harris's conjecture (arXiv alg-geom/9512015)](https://arxiv.org/pdf/alg-geom/9512015)
  - [Bombieri–Lang conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Bombieri%E2%80%93Lang_conjecture)
  - [Moduli theory and arithmetic of algebraic varieties (arXiv math/0311465)](https://arxiv.org/pdf/math/0311465)
  - [Bresciani (arXiv 2012.15765)](https://www.arxiv.org/abs/2012.15765)
