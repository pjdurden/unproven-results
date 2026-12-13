# Rational points on smooth proper varieties of general type are nowhere dense and lie in finitely many proper irreducible closed subsets

- Hypothesis: #11 Bombieri-Lang conjecture ([file](../../hypotheses/011-bombieri-lang-conjecture.md), [Lean](../../formal/H011.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [011-rational-points-on-smooth-proper-varieties-of-general-type-a-try1.lean](011-rational-points-on-smooth-proper-varieties-of-general-type-a-try1.lean)

## Result
Let K be a number field and X a smooth, proper, integral K-scheme of general type (as defined in the frozen statement). Then:

1. The Zariski closure of the set of K-rational points of X has empty interior, so the rational points are nowhere dense.
2. There are finitely many closed sets Z_1, ..., Z_n in X, each irreducible and none equal to all of X, whose union contains every K-rational point.

So the rational points sit inside a finite "exceptional locus" made of proper subvarieties.

## How it follows from the hypothesis
1. Apply the Hypothesis to (K, X, f). The set R of rational points is not dense, so the closed set C = closure R is not all of X.
2. X is integral, so it is an irreducible space. Any nonempty open set in an irreducible space is dense. If the interior of C were nonempty, it would be dense, so C would be dense and therefore R would be dense. That contradicts step 1, so the interior of C is empty.
3. Next, X is a Noetherian topological space:
   - Since f is proper, it is locally of finite type.
   - Spec K is Noetherian, so X is locally Noetherian.
   - Since f is proper, it is also quasi-compact. Spec K is compact, so X is compact.
   - A compact, locally Noetherian scheme is Noetherian, and its underlying space is a Noetherian space.
4. In a Noetherian space, every closed set is a finite union of irreducible closed sets. Apply this to C and get a finite set S of closed sets with C = sup S.
5. Each Z in S is contained in C. If some Z were all of X, then C would be all of X, so R would be dense, again contradicting step 1.
6. Every rational point lies in C, which is the sup of S. An induction over the finite set shows that every point of sup S lies in some Z in S.

## Why the hypothesis is needed
Without Bombieri-Lang, nothing stops the rational points of a variety of general type from being Zariski dense. In that case their closure is all of X, so it has nonempty interior. Also, a covering by finitely many proper closed sets cannot exist: the union of finitely many proper closed subsets of an irreducible space is itself a proper subset. Both conclusions fail as soon as one example has dense rational points. Ruling that out over every number field and in every dimension is exactly what the open conjecture claims. The other ingredients (Noetherianity from properness, irreducible decomposition, irreducibility of integral schemes) only turn "not dense" into these stronger structural statements.

```lean
open AlgebraicGeometry CategoryTheory TopologicalSpace

/-- Rational points on a smooth proper integral variety of general type over a number field
are nowhere dense, and they lie in finitely many proper irreducible closed subsets. -/
def Result : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of K)),
    AlgebraicGeometry.Smooth f → AlgebraicGeometry.IsProper f → IsGeneralType f →
      interior (closure (rationalPoints f)) = ∅ ∧
      ∃ S : Finset (Closeds X),
        (∀ Z ∈ S, IsIrreducible (Z : Set X) ∧ (Z : Set X) ≠ Set.univ) ∧
        rationalPoints f ⊆ ⋃ Z ∈ S, (Z : Set X)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** The English matches the Lean statement with no overclaims. Part 1 says the closure of the rational points has empty interior, which is what `interior (closure (rationalPoints f)) = ∅` says. Part 2 says there are finitely many proper irreducible closed sets whose union covers the rational points, which is what the `∃ S : Finset (Closeds X)` clause says. "Nowhere dense" is used correctly. The phrase "finite exceptional locus" in the English is only a paraphrase. It does not claim Lang's strong exceptional set, so it adds nothing beyond the Lean statement.

**From the wild part.** No. The Result is the hypothesis restated with routine point-set topology:
- X is integral, so its underlying space is irreducible. In an irreducible space, a set that is not dense has a closure with empty interior.
- X is proper over Spec K, so it is Noetherian. A proper closed set in a Noetherian space has finitely many irreducible components, and each one is proper.

Both clauses are equivalent to "not Zariski dense" within a few lines. The usual textbook statement of the weak Bombieri–Lang conjecture is already "rational points lie in a proper closed subset", which is a finite union of proper subvarieties. Nothing beyond the conjecture itself is gained, and the conjecture's content (or something equivalent to it) is the only substantial ingredient. The "why the hypothesis is needed" section confirms this: it shows the two statements are equivalent, not that one is a consequence of the other. This is a decorative repackaging of the hypothesis, not a new consequence of it.

**Novelty.** This form is standard. The weak Bombieri–Lang conjecture is commonly stated as the rational points lying in a proper Zariski-closed subset. Lang's version describes the exceptional set S(X) as a proper closed subset with finitely many components.

Search: "Bombieri-Lang conjecture rational points contained in proper Zariski closed subset finite union exceptional set".

Sources:
- [Bombieri–Lang conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Bombieri%E2%80%93Lang_conjecture)
- [Birational geometry for number theorists, arXiv math/0701105](https://arxiv.org/pdf/math/0701105)
- [Recent progress on the geometric Bombieri–Lang conjecture, arXiv 2607.02165](https://arxiv.org/pdf/2607.02165)
- [Lang's conjectures, Conjecture H, and uniformity, alg-geom/9505020](https://arxiv.org/pdf/alg-geom/9505020)

**Verdict:** Not worth keeping. It is the hypothesis in different words.
