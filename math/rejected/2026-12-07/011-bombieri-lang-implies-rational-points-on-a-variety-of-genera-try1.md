# Bombieri-Lang implies rational points on a variety of general type are nowhere dense, avoiding a dense open set

- Hypothesis: #11 Bombieri-Lang conjecture ([file](../../hypotheses/011-bombieri-lang-conjecture.md), [Lean](../../formal/H011.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [011-bombieri-lang-implies-rational-points-on-a-variety-of-genera-try1.lean](011-bombieri-lang-implies-rational-points-on-a-variety-of-genera-try1.lean)

## Result
Take a number field K and a smooth, proper, integral K-scheme X of general type (in the sense defined in the hypothesis). Then two things hold:

1. The Zariski closure of the set of K-rational points of X has empty interior. In other words, the rational points are nowhere dense.
2. There is a Zariski open set U that is dense in X and contains no K-rational point.

The converse also holds, so Result is equivalent to Hypothesis.

## How it follows from the hypothesis
1. Apply the hypothesis to K, X and f. This shows that the set R of rational points is not dense. So its closure Z is a closed set that is not all of X, and the complement of Z is nonempty.
2. X is integral, so its underlying space is irreducible. In an irreducible space, any two nonempty open sets meet.
3. Suppose the interior of Z were nonempty. Then it would meet the nonempty open set "complement of Z". But the interior of Z lies inside Z, so this is impossible. Therefore the interior of Z is empty, which is statement 1.
4. A set has empty interior exactly when its complement is dense. So U = complement of Z is a dense open set. Since R lies inside Z, U contains no rational point. This is statement 2.
5. Converse: if R were dense, Z would be all of X. Its interior would then be all of X, which is nonempty because X is integral. This contradicts statement 1.

## Why the hypothesis is needed
Statement 1 implies that R is not dense, which is exactly the Bombieri-Lang conclusion (step 5 proves this in Lean). So proving Result without the hypothesis would prove Bombieri-Lang for every smooth proper variety of general type over a number field, and that is open. The hypothesis supplies the non-density. The rest of the argument only turns it into the stronger topological statements, using the irreducibility of integral schemes.

```lean
open AlgebraicGeometry CategoryTheory

def Result : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of K)),
    AlgebraicGeometry.Smooth f → AlgebraicGeometry.IsProper f → IsGeneralType f →
      interior (closure (rationalPoints f)) = ∅ ∧
      ∃ U : Set X, IsOpen U ∧ Dense U ∧ Disjoint U (rationalPoints f)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Not worth keeping. This is the Bombieri–Lang hypothesis restated with a bit of general topology added.

- **Match.** Items 1 and 2 in the English say exactly what `Result` says: the closure of the rational points has empty interior, and there is a dense open set U with no rational points. The sentence "the converse also holds" is a remark about how `Result` relates to `Hypothesis`. It is not part of `Result`, and the write-up itself proves it in step 5, so I don't count it as overclaiming.
- **From wild: no.** The step from `Hypothesis` to `Result` uses nothing beyond basic topology. In an irreducible space, a closed set that isn't everything is nowhere dense, and its complement is a dense open set. The write-up itself shows the two statements are equivalent. So `Result` is the hypothesis said another way, and the only real input is the hypothesis's non-density, applied directly to the same K, X and f. Nothing new comes from the wild part.
- **Novelty: known.** The standard statement of Bombieri–Lang is already "the rational points lie in a proper Zariski closed subset". On an irreducible X, that is the same as "nowhere dense" and the same as "missing a dense open set". Lang's exceptional-set version and the refined version found in the search ask for even more: only finitely many rational points outside a proper closed set. No source writes out this particular equivalence, presumably because it is too routine to state.

Sources:
- [Bombieri–Lang conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Bombieri%E2%80%93Lang_conjecture)
- [arXiv 2607.02165 – Recent progress on the geometric Bombieri–Lang conjecture](https://arxiv.org/pdf/2607.02165)
- [arXiv alg-geom/9505020 – Lang's conjectures, Conjecture H, and uniformity](https://arxiv.org/pdf/alg-geom/9505020)
- [arXiv math/0701105 – Birational geometry for number theorists](https://arxiv.org/pdf/math/0701105)
- [arXiv 1502.07329 – Geometry and arithmetic of primary Burniat surfaces](https://arxiv.org/pdf/1502.07329)
