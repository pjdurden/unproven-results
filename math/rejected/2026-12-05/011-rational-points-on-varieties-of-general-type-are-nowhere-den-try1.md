# Rational points on varieties of general type are nowhere dense, and adding any non-dense set leaves them non-dense

- Hypothesis: #11 Bombieri-Lang conjecture ([file](../../hypotheses/011-bombieri-lang-conjecture.md), [Lean](../../formal/H011.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [011-rational-points-on-varieties-of-general-type-are-nowhere-den-try1.lean](011-rational-points-on-varieties-of-general-type-are-nowhere-den-try1.lean)

## Result
Let X be a smooth, proper, integral variety of general type over a number field K. Then:
1. The set of K-rational points of X is nowhere dense: the interior of its Zariski closure is empty.
2. Adding any non-dense set S of points to the rational points still gives a set that is not Zariski dense.

So the rational points cannot fill X, even after adding back a proper closed subset of exceptional points or any other non-dense set.

## How it follows from the hypothesis
1. Fix X and f. The hypothesis says the set R of rational points is not dense. So the closure of R is a proper closed subset of X, and its complement is a nonempty open set.
2. X is integral, so its underlying space is irreducible. In an irreducible space, any two nonempty open sets meet.
3. Nowhere density: suppose the interior W of the closure of R is nonempty. The complement of the closure of R is also a nonempty open set, by step 1. By step 2 the two sets share a point. That point is in the closure of R, because W is contained in it. It is also outside the closure of R. This is a contradiction, so the interior is empty.
4. Stability under unions: let S be non-dense. The complements of the closure of R and of the closure of S are nonempty open sets, so by step 2 they share a point x. The closure of R ∪ S is the closure of R union the closure of S, and x lies in neither one. So R ∪ S is not dense.

## Why the hypothesis is needed
Each part directly implies that rational points on varieties of general type over number fields are not Zariski dense. Taking S empty in part 2 gives exactly that statement. That is the full Bombieri-Lang conjecture, which is open in every dimension above one. Without the hypothesis, nothing stops R from being dense. Irreducibility then turns "not dense" into the two stronger statements above: R is nowhere dense, and it stays non-dense after adding any non-dense set.

```lean
open AlgebraicGeometry CategoryTheory

/-- On a smooth proper variety of general type over a number field, the rational points are
nowhere dense, and stay non-dense after adding any non-dense set of points. -/
def Result : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of K)),
    AlgebraicGeometry.Smooth f → AlgebraicGeometry.IsProper f → IsGeneralType f →
      interior (closure (rationalPoints f)) = ∅ ∧
        ∀ S : Set X, ¬ Dense S → ¬ Dense (rationalPoints f ∪ S)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English matches the Lean Result. Part 1 is "the interior of the closure of R is empty" and part 2 is "R ∪ S is not dense for every non-dense S". The closing gloss about adding back a proper closed subset of exceptional points is just a special case of part 2, so it doesn't overclaim.

This is not worth keeping. The Result is the Hypothesis with a small piece of general topology added on top:
- Setting S = ∅ in part 2 gives back exactly the Hypothesis. So the Result is at least as strong as the Hypothesis, and the two are equivalent.
- The only other input is that an integral scheme is irreducible. In an irreducible space, "not dense" already means "nowhere dense", and finite unions of non-dense sets stay non-dense, because any two nonempty open sets meet. This is standard textbook material and has nothing to do with arithmetic.
- The hypothesis supplies the whole conclusion and the proof adds nothing beyond it. That is the "restatement" case.

Novelty: the usual statement of Bombieri–Lang is that X(K) lies in a proper Zariski-closed subset. That is the same as "not dense", and for irreducible X it is the same as "nowhere dense". Saying that a union with another proper closed subset stays inside a proper closed subset is immediate. Nothing here is new. I ran one search ("Bombieri-Lang … not Zariski dense contained in proper closed subset … nowhere dense"). It found the standard formulations, and none of them treats this reformulation as a separate result, because it is trivial.

Sources:
- [Bombieri–Lang conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Bombieri%E2%80%93Lang_conjecture)
- [Birational geometry for number theorists, arXiv math/0701105](https://arxiv.org/pdf/math/0701105)
- [Recent progress on the geometric Bombieri–Lang conjecture, arXiv 2607.02165](https://arxiv.org/pdf/2607.02165)
- [Erdős–Ulam problem assuming Bombieri–Lang, arXiv 1501.00159](https://arxiv.org/pdf/1501.00159)
