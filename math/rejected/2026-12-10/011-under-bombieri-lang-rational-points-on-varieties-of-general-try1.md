# Under Bombieri-Lang, rational points on varieties of general type are nowhere dense

- Hypothesis: #11 Bombieri-Lang conjecture ([file](../../hypotheses/011-bombieri-lang-conjecture.md), [Lean](../../formal/H011.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [011-under-bombieri-lang-rational-points-on-varieties-of-general-try1.lean](011-under-bombieri-lang-rational-points-on-varieties-of-general-try1.lean)

## Result
Let K be a number field and X a smooth, proper, integral, positive-dimensional K-scheme of general type. Then the set of points of X that come from K-rational points is nowhere dense: the interior of its Zariski closure is empty. So no nonempty Zariski open subset of X has dense rational points.

## How it follows from the hypothesis
1. Fix K, X and f satisfying the assumptions. Write R for the set of images of K-rational points and C for its closure. The hypothesis says R is not dense, so C ≠ X.
2. Suppose, for contradiction, that the interior of C contains a point x.
3. X is integral, so it is irreducible. In particular the whole space is preirreducible: any two nonempty open subsets of X meet.
4. The interior of C is open and contains x. The complement of C is open because C is closed, and it is nonempty because C ≠ X (step 1).
5. By step 3 these two open sets share a point y. Then y lies in the interior of C, so y ∈ C, and y also lies in the complement of C. This is a contradiction.
6. So the interior of C is empty.

The `reverse` theorem proves the converse. X is nonempty, so a dense R would give C = X, whose interior is X itself and not empty.

## Why the hypothesis is needed
Without Bombieri-Lang, nothing rules out a variety of general type over a number field whose rational points are Zariski dense. For such a variety, the closure of the rational points would be all of X and its interior would be nonempty. Even for curves of genus at least 2 the statement is Faltings' theorem, and Mathlib does not have it. In higher dimensions it is open. The result fails exactly when the hypothesis fails: the `reverse` theorem shows the two statements are equivalent. Irreducibility is what turns "not dense" into the stronger "nowhere dense".

```lean
open AlgebraicGeometry CategoryTheory

/-- On every smooth proper variety of general type over a number field, the rational points
form a nowhere dense set: the interior of their Zariski closure is empty. -/
def Result : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of K)),
    AlgebraicGeometry.Smooth f → AlgebraicGeometry.IsProper f → IsGeneralType f →
      interior (closure (rationalPoints f)) = ∅
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English matches the Lean Result. Lean's `HasMaximalKodairaDim` requires `0 < d`, so the "positive-dimensional" wording is justified. "Nowhere dense" means the same as "the interior of the closure is empty", which also means no nonempty open subset has dense rational points.

The deduction adds nothing beyond the hypothesis. It is a basic topology fact: in an irreducible space, a proper closed subset has empty interior. So "not dense" and "nowhere dense" are the same thing. The submission's own `reverse` theorem shows Result ⇔ Hypothesis. Result just restates Bombieri-Lang with a one-line irreducibility argument, and the wild hypothesis is only passed through.

This is also already well known. The standard statement of Bombieri-Lang says the rational points lie in a proper Zariski-closed subset. For an irreducible X that is the same as being nowhere dense. The strong form, finitely many points outside a proper closed exceptional set, is stronger than this Result. No paper states the exact phrase "nowhere dense", but only because the equivalence is trivial. Not worth keeping.

Searches: "Bombieri-Lang conjecture rational points not Zariski dense contained in proper closed subset irreducible nowhere dense". Sources:
- [Wikipedia: Bombieri–Lang conjecture](https://en.wikipedia.org/wiki/Bombieri%E2%80%93Lang_conjecture)
- [Birational geometry for number theorists (arXiv math/0701105)](https://arxiv.org/pdf/math/0701105)
- [Geometry and arithmetic of primary Burniat surfaces (arXiv 1502.07329)](https://arxiv.org/pdf/1502.07329)
- [Bresciani, arXiv 2012.15765](https://www.arxiv.org/abs/2012.15765)
- [Recent progress on the geometric Bombieri–Lang conjecture (arXiv 2607.02165)](https://arxiv.org/pdf/2607.02165)
