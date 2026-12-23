# Anything dominating a variety of general type has non-dense rational points

- Hypothesis: #11 Bombieri-Lang conjecture ([file](../../hypotheses/011-bombieri-lang-conjecture.md), [Lean](../../formal/H011.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [011-anything-dominating-a-variety-of-general-type-has-non-dense-try1.lean](011-anything-dominating-a-variety-of-general-type-has-non-dense-try1.lean)

## Result
Let K be a number field and X a smooth, proper, integral K-scheme of general type. Let Y be **any** K-scheme with a K-morphism g : Y → X whose image is Zariski dense (that is, g is dominant). Then the K-rational points of Y are not Zariski dense in Y.

Y does not have to be smooth, proper, integral, of finite type or of general type. For example, this covers X × Z for any K-scheme Z, any open subscheme of such a product, and any variety that maps dominantly onto X. For these, nothing about the geometry of Y on its own would decide where its rational points can lie.

## How it follows from the hypothesis
1. Assume the rational points of Y are dense in Y. Call this set S.
2. Since g has dense image and is continuous, the image g(S) is dense in X (`DenseRange.dense_image`).
3. Each point of g(S) is the image of a K-rational point of X. Take y in S, given by a section s : Spec K → Y with s ≫ f_Y = id and y = s(p). Then s ≫ g is a section of f, because (s ≫ g) ≫ f = s ≫ (g ≫ f) = s ≫ f_Y = id. Its value at p is g(y).
4. So g(S) is contained in the rational points of X, and those are therefore dense in X (`Dense.mono`).
5. Bombieri-Lang applied to X says this is impossible. So S is not dense.

## Why the hypothesis is needed
No condition at all is placed on Y. All the arithmetic restriction comes from X, and the only input that limits where the rational points of X can lie is Bombieri-Lang. Also, the Result implies the Hypothesis: take Y = X and g = id. Proving the Result outright would therefore prove the Bombieri-Lang conjecture as formalized here. The `reverse` theorem below carries out this converse.

```lean
open AlgebraicGeometry CategoryTheory

/-- Rational points of any K-scheme dominating a smooth proper variety of general type over a
number field are not Zariski dense. -/
def Result : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X Y : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of K)) (fY : Y ⟶ Spec (CommRingCat.of K)) (g : Y ⟶ X),
    AlgebraicGeometry.Smooth f → AlgebraicGeometry.IsProper f → IsGeneralType f →
      g ≫ f = fY → DenseRange (fun y : Y => g y) → ¬ Dense (rationalPoints fY)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: This is not worth keeping.

**Match.** The English statement matches Result: "g has Zariski-dense image" is `DenseRange g`, Y is an arbitrary K-scheme, and the conclusion is that the rational points of Y are not dense. One caveat: the Lean `IsGeneralType` is a homemade stand-in for "general type" (regular pluriforms at every stalk, ratios forming a transcendence basis). I did not check that it is faithful, but Result and Hypothesis use the same definition, so this does not cause a mismatch.

**From wild.** The hypothesis is used only in a trivial way. The proof is about five lines of point-set topology: a section of Y composed with g is a section of X, and a continuous map with dense image sends a dense set to a dense set. After that, Bombieri-Lang for X is applied once, as given. The claim itself says that Result implies Hypothesis (take Y = X, g = id), so Result is just Bombieri-Lang restated, closed under a formal operation that is obvious. The only new content is the step from "dense image" to "rational points pushed forward", and that part has nothing to do with arithmetic.

The breadth of Y ("not smooth, proper, of finite type...") is presented as a selling point, but it adds nothing. Everything still rests on X, and dropping all conditions on Y only makes the argument even more formal.

**Novelty.** This is a textbook corollary. The literature states it directly: if X admits a dominant rational map to a positive-dimensional variety of general type, then X(k) is not dense. That is the "Lang variety" notion in Abramovich's work and in Caporaso–Harris–Mazur.
- Search: "Bombieri-Lang implies rational points not dense variety dominant map to variety of general type"
- [Abramovich, Lang's conjectures, Conjecture H, and uniformity (alg-geom/9505020)](https://arxiv.org/pdf/alg-geom/9505020)
- [Lang map / Lang dimension (alg-geom/9512015)](https://arxiv.org/pdf/alg-geom/9512015)
- [Birational geometry for number theorists (math/0701105)](https://arxiv.org/pdf/math/0701105)
- [Bresciani (2012.15765)](https://www.arxiv.org/abs/2012.15765)
- [MathWorld: Weak Bombieri–Lang](https://mathworld.wolfram.com/WeakBombieri-LangConjecture.html)
- [Wikipedia: Bombieri–Lang conjecture](https://en.wikipedia.org/wiki/Bombieri%E2%80%93Lang_conjecture)
