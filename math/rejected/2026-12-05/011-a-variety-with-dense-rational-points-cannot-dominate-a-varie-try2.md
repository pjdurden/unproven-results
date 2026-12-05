# A variety with dense rational points cannot dominate a variety of general type

- Hypothesis: #11 Bombieri-Lang conjecture ([file](../../hypotheses/011-bombieri-lang-conjecture.md), [Lean](../../formal/H011.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [011-a-variety-with-dense-rational-points-cannot-dominate-a-varie-try2.lean](011-a-variety-with-dense-rational-points-cannot-dominate-a-varie-try2.lean)

## Result
Let K be a number field and let X be a smooth, proper, integral K-scheme of general type, in the sense of the frozen definitions. Let Y be any K-scheme whose K-rational points are Zariski dense. Then no K-morphism g : Y → X is dominant: the image of g is never Zariski dense in X. For example, a unirational variety, or an abelian variety with dense K-points, never maps dominantly onto a variety of general type over K. The converse also holds: the Result implies the Hypothesis.

## How it follows from the hypothesis
1. Suppose g : Y → X is a K-morphism (g ≫ f = f_Y) whose image is dense. Suppose also that Y(K) is dense in Y. We derive a contradiction with the Hypothesis by showing that X(K) is dense.
2. g is continuous for the Zariski topology. A continuous map with dense range sends dense sets to dense sets. So g(Y(K)) is dense in X.
3. Every K-point of Y is sent to a K-point of X. If s : Spec K → Y is a section of f_Y, then s ≫ g is a section of f, because (s ≫ g) ≫ f = s ≫ (g ≫ f) = s ≫ f_Y = 𝟙. The point s ≫ g sends p to g(s(p)). So g(Y(K)) ⊆ X(K).
4. A set that contains a dense set is dense, so X(K) is dense. This contradicts the Hypothesis applied to X.
5. Converse: take Y = X, f_Y = f and g = 𝟙. The identity has dense range, so the Result gives the Hypothesis back.

## Why the hypothesis is needed
The conclusion is a statement about all K-schemes Y with dense rational points, including ones whose points are dense for arithmetic reasons. Taking Y = X with g the identity turns the Result back into the Hypothesis itself (step 5). So the Result cannot be proved without the full strength of Bombieri-Lang, and is equivalent to it. Steps 2 to 4 are what carry the conjecture from X to arbitrary dominating sources Y: rational points move forward along K-morphisms, and density moves forward along dominant maps.

```lean
open AlgebraicGeometry CategoryTheory

/-- Over a number field, a K-scheme with Zariski-dense rational points admits no dominant
K-morphism to a smooth proper variety of general type. -/
def Result : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of K)),
    AlgebraicGeometry.Smooth f → AlgebraicGeometry.IsProper f → IsGeneralType f →
      ∀ (Y : Scheme.{0}) (fY : Y ⟶ Spec (CommRingCat.of K)) (g : Y ⟶ X),
        g ≫ f = fY → Dense (rationalPoints fY) → ¬ DenseRange (fun y : Y => g y)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English adds a claim the Lean `Result` doesn't make: "The converse also holds: the Result implies the Hypothesis." `Result` only says that Bombieri-Lang applies to schemes that dominate X. Nothing in it states that the two are equivalent. The English also says Y is a "variety", but in the Lean, Y is any `Scheme` with no integrality, finiteness or separatedness assumptions. The examples (unirational varieties, abelian varieties) fit, but the statement claims more than `Result`.
- **FROM_WILD:** `Result` is the Hypothesis restated. Setting Y = X, f_Y = f and g = 𝟙 turns it back into the Hypothesis, as the write-up says in step 5. The forward direction uses only general facts: rational points push forward along K-morphisms, and a continuous map with dense image sends dense sets to dense sets. So the result is equivalent to the conjecture and adds nothing to it. That is the "restatement" case the rubric says to reject.
- **NOVELTY:** This is the standard "Lang dimension" observation. If X dominates a variety of general type, then Lang's conjecture says X(K) is not dense. It appears in Abramovich's survey, which credits Harris for the notion: [arXiv alg-geom/9512015](https://arxiv.org/pdf/alg-geom/9512015). The contrapositive, that varieties with potentially dense points don't dominate varieties of general type, is also standard folklore. See [the Wikipedia article](https://en.wikipedia.org/wiki/Bombieri%E2%80%93Lang_conjecture) and [Bresciani, arXiv 2012.15765](https://www.arxiv.org/abs/2012.15765).
- **Verdict:** Not worth keeping. It is a known corollary that is equivalent to the conjecture, and the English overstates what the Lean proves.

Search: "Bombieri-Lang conjecture implies variety dominated by variety with dense rational points not of general type" (standard).
