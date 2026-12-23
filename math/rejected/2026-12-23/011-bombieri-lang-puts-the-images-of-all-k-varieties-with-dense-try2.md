# Bombieri-Lang puts the images of all K-varieties with dense K-points inside one proper closed subset

- Hypothesis: #11 Bombieri-Lang conjecture ([file](../../hypotheses/011-bombieri-lang-conjecture.md), [Lean](../../formal/H011.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [011-bombieri-lang-puts-the-images-of-all-k-varieties-with-dense-try2.lean](011-bombieri-lang-puts-the-images-of-all-k-varieties-with-dense-try2.lean)

## Result
Let X be a smooth, proper, integral, positive-dimensional variety of general type over a number field K. Consider every K-morphism g : Y → X where Y is any K-scheme whose K-rational points are Zariski dense in Y. Examples of such Y are P^1_K, elliptic curves of positive rank over K, abelian varieties with dense K-points, and rational or unirational K-varieties. The union of the images g(Y) over all such maps lies inside one proper Zariski-closed subset Z of X.

So the part of the K-special locus that comes from K-defined maps is not Zariski dense. This is the arithmetic, K-defined version of Lang's geometric exceptional set statement. For example, a variety of general type over K cannot contain a Zariski-dense union of K-rational curves, or of images of K-abelian varieties with dense K-points.

## How it follows from the hypothesis
1. Take Z to be the Zariski closure of the set X(K) of rational points. Z is closed.
2. Z ≠ X. If Z = X, then X(K) is dense, which contradicts Bombieri-Lang applied to X.
3. Let g : Y → X be a map over K. If s is a K-section of Y, then s ≫ g is a K-section of X, because (s ≫ g) ≫ f = s ≫ fY = 1. So g sends Y(K) into X(K).
4. Take any y in Y. Since Y(K) is dense, y lies in the closure of Y(K). The map g is continuous, so g(y) lies in the closure of g(Y(K)).
5. By step 3, the closure of g(Y(K)) is contained in the closure of X(K), which is Z. So every point of the special locus lies in Z.

## Why the hypothesis is needed
The conclusion is about whole subvarieties, not about points. Nothing in the geometry of general-type varieties currently rules out a Zariski-dense union of K-rational curves, or of images of abelian varieties with dense K-points. Whether a surface of general type can contain infinitely many rational curves, in a pattern whose union is dense, is still an open problem. In the argument above, Bombieri-Lang is the only input that turns the density of points on each Y into one proper closed subset of X that works for every Y at once. Without it, step 2 fails, and Z could be all of X.

```lean
open AlgebraicGeometry CategoryTheory

/-- Points of `X` lying on the image of some `K`-morphism from a `K`-scheme whose rational
points are Zariski dense (rational curves, positive rank elliptic curves, etc.). -/
def specialLocus {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of K)) :
    Set X :=
  {x | ∃ (Y : Scheme.{0}) (fY : Y ⟶ Spec (CommRingCat.of K)) (g : Y ⟶ X),
    g ≫ f = fY ∧ Dense (rationalPoints fY) ∧ ∃ y, g y = x}

/-- On a smooth proper variety of general type over a number field, all images of
`K`-varieties with dense `K`-points lie in a single proper Zariski closed subset. -/
def Result : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of K)),
    AlgebraicGeometry.Smooth f → AlgebraicGeometry.IsProper f → IsGeneralType f →
      ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ specialLocus f ⊆ Z
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English claim states what Result says: one proper closed set Z contains the images of every K-morphism from a K-scheme with dense K-points. "Positive-dimensional" is built in, because `HasMaximalKodairaDim` requires `0 < d`. The section "Why the hypothesis is needed" oversells the result by suggesting it says something about rational curves beyond Bombieri-Lang. But that is commentary and does not change what is claimed.
- **FROM_WILD: NO, because Result just restates the Hypothesis.**
  - **Hypothesis implies Result in one step.** Take Z to be the closure of X(K). Any map over K sends Y(K) into X(K), and continuity then puts g(Y) inside Z. This is standard topology and uses nothing particular to general type.
  - **The converse also holds.** Take Y = Spec K. It is a K-scheme whose K-points are trivially dense, and its morphisms over K into X are exactly the K-rational points. So every rational point lies in `specialLocus f`. Then Result says X(K) sits inside a proper closed Z, which means X(K) is not dense. That is the Hypothesis.
  - **So Result and Hypothesis are equivalent.** The hypothesis is used only by applying it to X, and it is the whole of the content. Including Y like rational curves or abelian varieties adds nothing, because their images are swallowed by the closure of X(K).
- **NOVELTY:**
  - It is standard that Bombieri-Lang is equivalent to "X(K) lies in a proper closed subvariety", and that images of subvarieties with dense K-points fall inside the closure of X(K) ([MathWorld](https://mathworld.wolfram.com/Bombieri-LangConjecture.html), [Wikipedia](https://en.wikipedia.org/wiki/Bombieri%E2%80%93Lang_conjecture)).
  - The genuinely interesting refinement is Lang's special or exceptional set Sp(X), the closure of images of non-constant maps from abelian varieties, together with the conjecture about it. That is a different statement and is already in the literature ([arXiv:2607.02165](https://arxiv.org/pdf/2607.02165)).
  - Side note: [arXiv:2612.13015](https://arxiv.org/pdf/2612.13015) reports that Alpöge announced a proof of Vojta's conjecture, and with it Bombieri-Lang, on 2026-12-07. I could not confirm this independently.
  - Other source seen: [Bresciani, arXiv:2012.15765](https://www.arxiv.org/abs/2012.15765).
- **Verdict:** Not worth keeping. It is the conjecture restated with a trivial closure argument added.
