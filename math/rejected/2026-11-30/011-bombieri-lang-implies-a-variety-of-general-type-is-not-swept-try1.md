# Bombieri-Lang implies a variety of general type is not swept out by images of varieties with dense rational points

- Hypothesis: #11 Bombieri-Lang conjecture ([file](../../hypotheses/011-bombieri-lang-conjecture.md), [Lean](../../formal/H011.lean))
- Date: 2026-11-30
- Status: REJECTED
- Lean: [011-bombieri-lang-implies-a-variety-of-general-type-is-not-swept-try1.lean](011-bombieri-lang-implies-a-variety-of-general-type-is-not-swept-try1.lean)

## Result
Let K be a number field and X a smooth, proper, integral K-scheme of general type and positive dimension. Take any family (Y_i), i ∈ ι, of K-schemes, each with Zariski-dense K-rational points. Take any K-morphisms g_i : Y_i → X. Then the union of the images g_i(Y_i) is not Zariski dense in X.

The family can be any size, even uncountable. Two consequences follow. First, the union of all images of K-morphisms P^1_K → X (the rational curves on X defined over K) lies in a proper closed subset. Second, no K-variety with dense K-points maps dominantly to X. This is an arithmetic, K-rational version of "general type varieties are not uniruled". It also rules out covering X by images of tori, or of abelian varieties whose K-points are dense.

## How it follows from the hypothesis
1. **Rational points push forward.** Let s : Spec K → Y_i be a section of Y_i → Spec K and p a point with s(p) = y. Then s ≫ g_i is a section of X → Spec K, because (s ≫ g_i) ≫ f = s ≫ f_{Y_i} = id. Its value at p is g_i(y). So g_i maps Y_i(K) into X(K) (lemma `ratPt_map`).
2. **Each image lies in the closure of X(K).** g_i is continuous, so g_i(closure S) ⊆ closure(g_i(S)). Here S = Y_i(K) is dense, so its closure is all of Y_i. With step 1 this gives g_i(Y_i) ⊆ closure(g_i(Y_i(K))) ⊆ closure(X(K)) (lemma `closure_sub`).
3. **The union lies there too.** Taking the union over all i, ⋃ g_i(Y_i) ⊆ closure(X(K)). No finiteness is needed, because each piece already sits inside the single closed set closure(X(K)).
4. **Contradiction.** If the union were dense, then closure(X(K)) would be dense. A set whose closure is dense is itself dense, so X(K) would be Zariski dense. Bombieri-Lang applied to X rules this out.

## Why the hypothesis is needed
Take the family with one member, Y = X and g = id. Then the Result says exactly that X(K) is not dense. So the Result implies Bombieri-Lang, and the Lean file proves this converse as `reverse`. Proving the Result without the hypothesis would therefore settle Bombieri-Lang, which is open. The hypothesis is used exactly once, in step 4. Steps 1 to 3 are the general mechanism that turns non-density of X(K) into a ban on any K-rational family of dense-point varieties sweeping out X.

```lean
open AlgebraicGeometry CategoryTheory

/-- Bombieri-Lang consequence: a positive dimensional smooth proper variety of general type
over a number field `K` is not swept out by images of `K`-schemes with Zariski dense
`K`-rational points, for families of any size. -/
def Result : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of K)),
    AlgebraicGeometry.Smooth f → AlgebraicGeometry.IsProper f → IsGeneralType f →
    ∀ (ι : Type) (Y : ι → Scheme.{0}) (fY : ∀ i, Y i ⟶ Spec (CommRingCat.of K))
      (g : ∀ i, Y i ⟶ X),
      (∀ i, g i ≫ f = fY i) → (∀ i, Dense (rationalPoints (fY i))) →
      ¬ Dense (⋃ i, Set.range (fun y : Y i => g i y))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English describes the Lean `Result` accurately. It covers any index type ι, any K-schemes Y_i with dense rational points, and K-morphisms g_i that commute over Spec K, and concludes that the union of the images is not dense. "Positive dimension" comes from `0 < d` inside `HasMaximalKodairaDim`. The two named consequences (the K-rational curves P¹ → X, and no dominant map from a K-variety with dense points) are special cases of the Result, so the English doesn't claim more than the Lean does. The "not uniruled" and tori/abelian-variety remarks are commentary only. I did not check whether the custom `IsGeneralType` encoding is faithful. That affects whether `Hypothesis` really is Bombieri–Lang, not whether the English matches `Result`.
- **FROM_WILD: NO.** The Result is equivalent to the Hypothesis. The submission says so itself: taking ι with one member, Y = X and g = id gives Bombieri–Lang back, and the file proves this as `reverse`. The forward direction is basic topology. Rational points map to rational points, continuous maps send the closure of a set into the closure of its image, and if a union lies inside closure(X(K)) and is dense, then X(K) is dense. Nothing about general type, heights or arithmetic is used. The hypothesis is just moved through a closure argument, so this is a restatement of Bombieri–Lang and doesn't add anything.
- **NOVELTY: KNOWN.** Saying "not Zariski dense" is the same as saying all K-points lie in a proper closed subset. Then any image of a K-variety with dense K-points lands in that subset, and that is a textbook consequence of the conjecture. The search turned up a closely related standard consequence: if X has dense rational points, it has no dominant rational map onto a positive-dimensional variety of general type. The exceptional-set version (Lang) is stronger than this Result. Searched: "Bombieri-Lang conjecture implies rational curves defined over K on variety of general type lie in proper closed subset; no dominant map from variety with dense rational points".
- **Verdict:** not worth keeping. It is equivalent to the hypothesis by a few lines of point-set topology, and the consequence is folklore.

Sources:
- [Bombieri–Lang conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Bombieri%E2%80%93Lang_conjecture)
- [Birational geometry for number theorists, arXiv math/0701105](https://arxiv.org/pdf/math/0701105)
- [Geometry and arithmetic of primary Burniat surfaces, arXiv 1502.07329](https://arxiv.org/pdf/1502.07329)
- [On the Bombieri–Lang Conjecture over finitely generated fields, arXiv 2012.15765](https://www.arxiv.org/abs/2012.15765)
- [Recent progress on the geometric Bombieri–Lang conjecture, arXiv 2607.02165](https://arxiv.org/pdf/2607.02165)
