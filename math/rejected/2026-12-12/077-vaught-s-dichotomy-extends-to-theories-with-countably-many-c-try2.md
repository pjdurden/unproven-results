# Vaught's dichotomy extends to theories with countably many completions

- Hypothesis: #77 Vaught conjecture ([file](../../hypotheses/077-vaught-conjecture.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [077-vaught-s-dichotomy-extends-to-theories-with-countably-many-c-try2.lean](077-vaught-s-dichotomy-extends-to-theories-with-countably-many-c-try2.lean)

## Result
Let T be any first-order theory in a countable language. T does not have to be complete. Suppose T has only countably many maximal consistent extensions, that is, countably many completions. Then, counted up to isomorphism, T has either at most countably many countable models or exactly continuum many. In particular, this covers every theory with finitely many completions.

## How it follows from the hypothesis
1. **Restricting to a subtheory.** Suppose T ⊆ S. Then every countable model of S is also a countable model of T. Isomorphic models stay isomorphic, so this gives a map `restrictClass` from the isomorphism classes of S to the isomorphism classes of T.
2. **The restriction map is injective.** An isomorphism of L-structures does not depend on which theory the structures are viewed as models of. So two models of S that are isomorphic as models of T are also isomorphic as models of S. To get this from an equality in the quotient, the proof lifts the predicate "isomorphic to M" to the quotient (`iso_of_quot_eq`, `restrictClass_injective`).
3. **Splitting into completions.** Let E be the set of complete, maximal extensions S ⊇ T. Every countable model M of T is a model of its complete theory Th(M), and Th(M) is in E. So the map from Σ_{S ∈ E} {countable models of S}/≅ to {countable models of T}/≅ is surjective (`sigmaToClasses_surjective`).
4. E is countable by assumption. The hypothesis applies to each complete S in E: S has either at most ℵ₀ classes or exactly 𝔠 classes.
5. **Case A: every S in E has at most ℵ₀ classes.** Then the Σ-type is a countable union of countable sets, so it is countable. The classes of T are a surjective image of it, so they are countable too.
6. **Case B: some S₀ in E has 𝔠 classes.** Step 2 gives an injection from the classes of S₀ into the classes of T, so T has at least 𝔠 classes. For the upper bound, each fiber has at most 𝔠 classes, so it embeds into Set ℕ. Together with an injection E → ℕ, this embeds the Σ-type into ℕ × Set ℕ, which has cardinality ℵ₀·𝔠 = 𝔠. By step 3, T has at most 𝔠 classes. So T has exactly 𝔠 classes.

## Why the hypothesis is needed
A complete theory has exactly one maximal extension (`maximal_ext_unique`). So the Result covers every complete theory in a countable language, and for those theories it says exactly what Vaught's conjecture says (`reverse`). The Result is therefore equivalent to the hypothesis. The hypothesis is an open problem, so the Result cannot be proved without settling Vaught's conjecture.

```lean
open FirstOrder FirstOrder.Language in
/-- A theory in a countable language with only countably many completions has
either at most countably many or exactly continuum many countable models,
counted up to isomorphism. -/
def Result : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory),
    {S : L.Theory | T ⊆ S ∧ S.IsMaximal}.Countable →
      Cardinal.mk (CountableModelClasses T) ≤ Cardinal.aleph0 ∨
      Cardinal.mk (CountableModelClasses T) = Cardinal.continuum
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English matches the Lean. In the Lean, a countable model is a countable `ModelType`, and the classes are the quotient by L-isomorphism. The condition "countably many maximal theories containing T" is exactly "countably many completions". The bound is ≤ℵ₀ or exactly 𝔠, the same as in the Hypothesis. The English's "covers every theory with finitely many completions" is a fair consequence of the Lean.
- **FROM_WILD ,  NO.** This is the conjecture restated, not a new result.
  - The submission says itself that the Result is equivalent to the Hypothesis (`reverse`, via `maximal_ext_unique`). By the referee rules, a restatement gets NO.
  - The proof from the Hypothesis is routine counting: split T's models by completion, restrict back, and use ℵ₀·𝔠 = 𝔠. The open part of the conjecture is not doing any new work beyond being applied to each completion.
  - The countability condition doesn't add much either. A countable theory's completions form a closed subset of Cantor space. If there are uncountably many, there are 𝔠 many (perfect set property), and then T has 𝔠 non-isomorphic countable models anyway. So the Result is essentially Vaught's conjecture for all countable theories, complete or not. That is a standard folklore version.
- **NOVELTY ,  KNOWN.** I ran one search, for "Vaught's conjecture incomplete theory countably many completions equivalent formulation". It found nothing using this exact phrasing. But the Encyclopedia of Mathematics says variants of the conjecture have been stated for incomplete theories. Reducing an incomplete theory to its completions, as done here, is a standard textbook step.
- **Verdict:** Not worth keeping.

Sources:
- [Vaught conjecture – Wikipedia](https://en.wikipedia.org/wiki/Vaught_conjecture)
- [Vaught conjecture – Encyclopedia of Mathematics](https://encyclopediaofmath.org/wiki/Vaught_conjecture)
- [A computability theoretic equivalent to Vaught's conjecture (arXiv 1206.5682)](https://arxiv.org/pdf/1206.5682)
- [The number of countable models of first-order theories (arXiv 2508.06854)](https://arxiv.org/html/2508.06854v1)
