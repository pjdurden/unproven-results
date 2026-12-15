# Schemes dominating a general-type variety over a number field have non-dense rational points

- Hypothesis: #11 Bombieri-Lang conjecture ([file](../../hypotheses/011-bombieri-lang-conjecture.md), [Lean](../../formal/H011.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [011-schemes-dominating-a-general-type-variety-over-a-number-fiel-try1.lean](011-schemes-dominating-a-general-type-variety-over-a-number-fiel-try1.lean)

## Result

Let `K` be a number field, let `X` be a smooth proper integral `K`-scheme of general type, and let `Y` be *any* `K`-scheme (no smoothness, properness, integrality, or dimension assumption) equipped with a `K`-morphism `g : Y ⟶ X` whose image is Zariski dense. Then the `K`-rational points of `Y`, with its induced structure map `g ≫ f`, are not Zariski dense in `Y`.

In words: non-density of rational points is inherited *upward* along dominant maps. A singular, open, or high-dimensional variety that dominates some variety of general type can never have a Zariski-dense set of rational points, even though that variety itself satisfies none of the hypotheses under which the geometric dichotomy is stated. This is the form in which such a dichotomy is actually applied: one rarely studies a general-type variety directly, one maps the variety of interest onto one.

## How it follows from the hypothesis

1. Suppose, for contradiction, that `rationalPoints (g ≫ f)` is dense in `Y`.
2. Sections push forward: if `s : Spec K ⟶ Y` satisfies `s ≫ (g ≫ f) = 𝟙`, then `s ≫ g : Spec K ⟶ X` satisfies `(s ≫ g) ≫ f = 𝟙` by associativity, and it hits `g (s p)`. Hence the set-theoretic image of `rationalPoints (g ≫ f)` under `g` is contained in `rationalPoints f`.
3. Density transfers along a map with dense image: for a continuous `g` with `Set.range g` dense and `S` dense, `g '' S` is dense. (Proof: every `g y` lies in `closure (g '' S)`, because a neighbourhood `U` of `g y` pulls back to a neighbourhood of `y`, which meets `S`; so `Set.range g ⊆ closure (g '' S)`, hence `univ = closure (Set.range g) ⊆ closure (g '' S)`.)
4. Therefore `g '' rationalPoints (g ≫ f)` is dense in `X`, and by step 2 and monotonicity of density, `rationalPoints f` is dense in `X`.
5. But `f` is smooth, proper and of general type over the number field `K`, so the hypothesis forbids exactly this. Contradiction.

## Why the hypothesis is needed

Everything in steps 1 to 4 is formal: it converts density upstairs into density downstairs and says nothing about arithmetic. The only arithmetic input is the final step, and it is indispensable: taking `Y = X` and `g = 𝟙` (whose image is all of `X`, hence dense) recovers the hypothesis verbatim from the Result, so the Result is exactly as strong as the wild claim and cannot be proved by any argument weaker than it. This converse is included as `reverse`. What the Result adds is the removal of all hypotheses on the source: it is a statement about arbitrary schemes, obtained from a statement about smooth proper varieties of general type.

```lean
open AlgebraicGeometry CategoryTheory

/-- A morphism of schemes is dominant when its image is Zariski dense. -/
def HasDenseImage {X Y : Scheme.{0}} (g : Y ⟶ X) : Prop :=
  Dense (Set.range (fun y : Y => g y))

/-- Non-density of rational points propagates upward: any `K`-scheme `Y` admitting a dominant
`K`-morphism to a smooth proper integral `K`-scheme of general type has non-dense rational
points, whatever the singularities, dimension or non-properness of `Y`. -/
def Result : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X Y : Scheme.{0})
    [AlgebraicGeometry.IsIntegral X] (f : X ⟶ Spec (CommRingCat.of K)) (g : Y ⟶ X),
    AlgebraicGeometry.Smooth f → AlgebraicGeometry.IsProper f → IsGeneralType f →
    HasDenseImage g → ¬ Dense (rationalPoints (g ≫ f))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The body of the English claim matches the Lean: X is smooth, proper, integral and of general type over a number field, Y is an arbitrary K-scheme, g has dense image, and the K-points of Y under `g ≫ f` are not dense. Two quibbles, neither of which changes the claim:
- The title omits "smooth proper".
- The text says Y "itself satisfies none of the hypotheses". It should say Y "need not satisfy" them, since Y = X is allowed.

**FROM_WILD.** The Result does need the hypothesis and is not provable from known mathematics. It still fails the test, because it is a restatement:
- Setting Y = X and g = 𝟙 gives back the hypothesis verbatim. The claim says so itself and includes the converse as `reverse`.
- The forward direction is purely formal. Sections push forward along g, and the image of a dense set under a continuous map with dense range is dense. The hypothesis is then applied once, as a black box, to the same X.
- The "added generality" of an arbitrary Y has no arithmetic or geometric content. The same argument works for any property of X that forbids dense rational points, and general type is never used.
- No new consequence is extracted, unlike the uniform bounds of Caporaso–Harris–Mazur and Pacelli, where the conjecture is applied to auxiliary varieties that have to be constructed.

**NOVELTY.** This is a standard textbook remark, found in at least two sources. I read both through extracted text of the ar5iv versions.
- Abramovich, "Birational geometry for number theorists", Proposition 1.5.1. It assumes Lang's conjecture and a dominant rational map X → Z with Z a positive-dimensional variety of general type, and concludes "Then X(k) is not Zariski-dense in X." It allows rational maps, so for varieties it is more flexible than the Result. https://arxiv.org/abs/math/0701105
- Abramovich, "Lang maps and Harris's conjecture", Section 0: "this implies that if X is a variety which only dominates a variety of general type then X(K) is still not dense in X." Section 2 restates it for varieties of positive Lang dimension. https://arxiv.org/abs/alg-geom/9512015
- The same idea underlies the Campana and Hassett–Tschinkel work on special and weakly special varieties and potential density. This came from search results only; I did not open those papers.

I did not find the wording for arbitrary K-schemes Y, but that extension is cosmetic, since the same topological argument applies unchanged.

**Searches:** "Bombieri-Lang conjecture variety dominates a variety of general type rational points not Zariski dense dominant map"; "Campana special varieties potentially dense rational points dominant rational map to variety of general type Lang conjecture weakly special".

**Verdict:** not worth keeping.
