# Over a number field, a variety of general type has one proper closed set that contains every image of every K-scheme's rational points

- Hypothesis: #11 Bombieri-Lang conjecture ([file](../../hypotheses/011-bombieri-lang-conjecture.md), [Lean](../../formal/H011.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [011-over-a-number-field-a-variety-of-general-type-has-one-proper-try2.lean](011-over-a-number-field-a-variety-of-general-type-has-one-proper-try2.lean)

## Result
Let K be a number field and X a smooth, proper, integral K-scheme of general type. Then there is a single closed subset Z ⊊ X with this property: for every K-scheme Y (of any kind) and every K-morphism g : Y → X, g sends the Zariski closure of Y(K) into Z.

In particular:
- If Y is irreducible and its K-points are Zariski dense, then g(Y) ⊆ Z.
- The union of the images of all such Y, over all of them, is not Zariski dense in X.

So Z behaves like Lang's exceptional set for maps from arithmetically dense spaces. It is uniform: it does not depend on Y or on g.

## How it follows from the hypothesis
1. Let Z be the Zariski closure of X(K) inside X. Z is closed.
2. Bombieri-Lang says X(K) is not dense. Since a set is dense exactly when its closure is everything, Z ≠ X.
3. Take any K-scheme Y with structure map e, and a morphism g : Y → X with g ≫ f = e. If s : Spec K → Y is a section of e, then s ≫ g is a section of f, because (s ≫ g) ≫ f = s ≫ e = 𝟙. Its image point is g(s(p)). So g maps Y(K) into X(K).
4. g is continuous, so it maps the closure of Y(K) into the closure of X(K), which is Z.

## Why the hypothesis is needed
Without Bombieri-Lang, Z could be the whole of X. Step 2, the claim that Z is a proper subset, is exactly what the conjecture supplies. No unconditional result gives a proper closed subset of a general-type variety that catches all rational points in all dimensions. The topological steps 3 and 4 then turn this into a statement about every Y at once, using one Z for all of them.

This is close to the hypothesis itself. Taking Y = X and g = the identity gets Bombieri-Lang back, so the two are equivalent, and the new content is only that a single Z works for every Y.

```lean
open AlgebraicGeometry CategoryTheory

/-- A uniform exceptional set: one proper closed subset of a general-type variety over a number
field that contains the image of the closure of the rational points of every `K`-scheme mapping
to it. -/
def Result : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of K)),
    AlgebraicGeometry.Smooth f → AlgebraicGeometry.IsProper f → IsGeneralType f →
      ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧
        ∀ (Y : Scheme.{0}) (e : Y ⟶ Spec (CommRingCat.of K)) (g : Y ⟶ X), g ≫ f = e →
          ∀ y ∈ closure (rationalPoints e), g y ∈ Z
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English says the same thing as Result: one closed Z ≠ X such that, for every K-scheme Y and every K-morphism g : Y → X, g sends the closure of Y(K) into Z. The "In particular" bullets follow from that and claim nothing extra. One phrase goes too far: "Z behaves like Lang's exceptional set". In the literature, Lang's exceptional set is the Zariski closure of images of non-constant maps from abelian varieties (or of subvarieties not of general type). The Z here is just the closure of X(K). Because the text presents this only as an analogy, I don't count it as a mismatch, but the wording is misleading.
- **FROM_WILD: NO.** Result is the hypothesis repackaged. The proof takes Z = closure of X(K). Bombieri–Lang gives Z ≠ X directly. Everything else is basic facts: a section composed with g is again a section, and continuous maps send closures into closures. Setting Y = X and g = id gives the hypothesis back, and the write-up admits the two are equivalent. The "uniform over all Y" part costs nothing, because any K-point of Y maps to a K-point of X. So the conjecture is only used as a restatement.
- **NOVELTY: KNOWN.** This is the standard weak form of Bombieri–Lang (X(K) is not Zariski dense) plus the fact that its closure is functorial. In particular, "rational points on a K-scheme with dense K-points map into Z" is the usual remark that such images can't be of general type. The literature's actual exceptional-set statements (Lang's strong form, and the special set Sp(X) in arXiv:2012.15765) are stronger than this and are not what Result proves.
- **Verdict:** Don't keep it. It is a tautological restatement of the hypothesis.

Sources:
- [Bombieri–Lang conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Bombieri%E2%80%93Lang_conjecture)
- [arXiv:2012.15765](https://www.arxiv.org/abs/2012.15765)
- [Recent progress on the geometric Bombieri–Lang conjecture, arXiv:2607.02165](https://arxiv.org/pdf/2607.02165)
- [Invitation to integral and rational points on curves and surfaces, arXiv:1407.7750](https://arxiv.org/pdf/1407.7750)
