# Bombieri-Lang implies that in every affine chart the rational points satisfy a nontrivial equation

- Hypothesis: #11 Bombieri-Lang conjecture ([file](../../hypotheses/011-bombieri-lang-conjecture.md), [Lean](../../formal/H011.lean))
- Date: 2026-11-30
- Status: REJECTED
- Lean: [011-bombieri-lang-implies-that-in-every-affine-chart-the-rationa-try2.lean](011-bombieri-lang-implies-that-in-every-affine-chart-the-rationa-try2.lean)

## Result
Let X be a smooth, proper, integral K-scheme of general type over a number field K, with positive dimension. Take any nonempty affine open U of X, with ring of functions A = Γ(X, U). Then some function s in A has these two properties:
1. s is nontrivial: its non-vanishing locus D(s) is nonempty.
2. s vanishes at every K-rational point of X that lies in U.

So in every affine chart, all K-points are cut out by one nonzero polynomial equation. The chart can be anywhere, including charts far from where the K-points are.

## How it follows from the hypothesis
1. Bombieri-Lang says the set X(K) of rational points is not dense. So its closure Z is a proper closed subset, and the complement W = X \ Z is a nonempty open set.
2. X is integral, so it is irreducible. Two nonempty open subsets of an irreducible space always meet. So U ∩ W contains a point y.
3. U is affine, and W is an open neighbourhood of y. So there is a basic open D(s), with s ∈ Γ(X, U), such that y ∈ D(s) ⊆ W.
4. D(s) contains y, so it is nonempty (property 1).
5. Take a K-point x in U. It lies in Z, so it is not in W, so it is not in D(s). That means s vanishes at x (property 2).

## Why the hypothesis is needed
Without Bombieri-Lang, this is open. Take a variety of general type with dense rational points. On any affine chart, every nonzero s has a nonempty D(s), and that open set would contain a K-point. So no s with both properties could exist. The statement is not proved for any number field and any dimension at least 2 without the conjecture.

The geometry matters too. On the projective line over ℚ, the rational points are dense. So the conclusion fails for varieties that are not of general type. The only step that can supply the proper closed set Z in step 1 is the hypothesis. Steps 2 to 5 then turn that topological fact into an equation on every affine chart.

```lean
open AlgebraicGeometry CategoryTheory

/-- Bombieri-Lang consequence: on a positive dimensional smooth proper variety of general type
over a number field, in every nonempty affine chart `U` there is a function `s` on `U`, not
vanishing identically (its basic open is nonempty), which vanishes at every `K`-rational point
lying in `U`. -/
def Result : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of K)),
    AlgebraicGeometry.Smooth f → AlgebraicGeometry.IsProper f → IsGeneralType f →
    ∀ U : X.Opens, IsAffineOpen U → (U : Set X).Nonempty →
      ∃ s : Γ(X, U), X.basicOpen s ≠ ⊥ ∧
        ∀ x ∈ rationalPoints f, x ∈ U → x ∉ X.basicOpen s
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches the Lean `Result`: every nonempty affine open U has some s ∈ Γ(X,U) with D(s) ≠ ∅ that vanishes at every rational point in U. Both carry the same hypotheses (smooth, proper, integral, general type; positive dimension comes from the `0 < d` inside `IsGeneralType`). One small overstatement: the English says the K-points are "cut out by" one equation. In fact they only lie inside its zero set. This does not change the Lean meaning.
- **Not from the wild part.** Result is just the hypothesis restated, and the two are equivalent. The forward direction is steps 2–5, which are basic topology: X is irreducible, and basic opens form a basis on an affine open. For the converse, if X(K) were dense it would meet the nonempty open D(s) ⊆ U, so no such s could exist. So for each (K, X, f), "X(K) is not dense" and "every nonempty affine chart has a nonzero s vanishing on X(K) ∩ U" are the same statement. The hypothesis is used whole, but in a trivial way: only the topology changes, and no geometry or arithmetic is added. The document's own "Why the hypothesis is needed" section in effect proves the converse, which confirms that this is a restatement. There is no new consequence, unlike the Caporaso–Harris–Mazur uniformity result.
- **Novelty.** The standard texts already state Bombieri–Lang as "X(K) is contained in a proper Zariski-closed subset." In any nonempty affine chart that is the same as saying X(K) satisfies a nontrivial equation. This is a textbook rephrasing, not a new result. (One search: "Bombieri-Lang conjecture rational points contained in proper closed subvariety equivalent not Zariski dense".)
- **Verdict:** don't keep it. It is an equivalent reformulation of the hypothesis.

Sources:
- [Bombieri–Lang conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Bombieri%E2%80%93Lang_conjecture)
- [Recent progress on the geometric Bombieri–Lang conjecture (arXiv 2607.02165)](https://arxiv.org/pdf/2607.02165)
- [Geometry and arithmetic of primary Burniat surfaces (arXiv 1502.07329)](https://arxiv.org/pdf/1502.07329)
- [Birational geometry for number theorists (arXiv math/0701105)](https://arxiv.org/pdf/math/0701105)
