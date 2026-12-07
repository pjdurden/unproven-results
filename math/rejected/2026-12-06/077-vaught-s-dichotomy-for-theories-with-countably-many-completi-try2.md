# Vaught's dichotomy for theories with countably many completions

- Hypothesis: #77 Vaught conjecture ([file](../../hypotheses/077-vaught-conjecture.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [077-vaught-s-dichotomy-for-theories-with-countably-many-completi-try2.lean](077-vaught-s-dichotomy-for-theories-with-countably-many-completi-try2.lean)

## Result
Let T be a first-order theory in a countable language. T need not be complete. Suppose only countably many distinct complete theories occur as the full theory of a countable model of T. Then T has either at most countably many countable models up to isomorphism, or exactly continuum many.

In Lean, `realizedCompletions T` is the set of complete theories of countable models of T. By downward Löwenheim-Skolem this is the same as the set of completions of T. The condition is that this set is countable. Every complete theory meets the condition, because all of its countable models share one complete theory. So the Result gives back Vaught's conjecture (see `reverse`).

## How it follows from the hypothesis
1. Isomorphism of countable models is an equivalence relation. So two models give the same class exactly when they are isomorphic (`iso_equivalence`, `classes_mk_eq_iff`).
2. Each S in `realizedCompletions T` has the form `completeTheory M` for some countable model M of T. So T ⊆ S (`completions_subset`), and S is complete (`completions_isComplete`).
3. If T ⊆ S, every countable model of S is also a countable model of T, and isomorphism means the same thing for both theories. This gives an injective map from S-classes to T-classes (`liftClasses`, `liftClasses_injective`).
4. Every countable model M of T is a model of its own complete theory S_M. So the class of M is the image of an S_M-class. This makes the map from Σ (S in completions), classes(S) to classes(T) surjective (`sigmaToClasses_surjective`).
5. Apply the hypothesis to each completion S. Each one has at most ℵ₀ classes or exactly 𝔠 classes, so at most 𝔠 classes either way.
6. Case 1: every completion has countably many classes. Then the sigma type is a countable union of countable sets, so it is countable. The surjection from step 4 shows that T has at most ℵ₀ classes.
7. Case 2: some completion S has uncountably many classes. By step 5 it has exactly 𝔠 classes. The injection from step 3 gives 𝔠 ≤ #classes(T). The surjection from step 4, together with step 5, gives #classes(T) ≤ Σ_S 𝔠 ≤ ℵ₀ · 𝔠 = 𝔠. So #classes(T) = 𝔠.

## Why the hypothesis is needed
The countable models of T are the countable models of all its completions taken together. Suppose one completion had an uncountable number of countable models strictly below 𝔠, for example ℵ₁ when CH fails. Then T would have that many too, and the dichotomy would fail for T. The hypothesis also supplies the upper bound of 𝔠 for each completion. `reverse` proves that the Result implies the Hypothesis, because a complete theory has exactly one realized completion.

```lean
open FirstOrder FirstOrder.Language in
/-- The complete theories of the countable models of `T`, i.e. the completions of `T`
that have a countable model (by downward Löwenheim-Skolem, all of them). -/
def realizedCompletions {L : FirstOrder.Language.{0, 0}} (T : L.Theory) : Set L.Theory :=
  Set.range (fun M : CountableModel T => L.completeTheory M.1)

open FirstOrder FirstOrder.Language in
/-- Vaught's dichotomy for arbitrary (possibly incomplete) theories with countably many
completions. -/
def Result : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory),
    (realizedCompletions T).Countable →
      Cardinal.mk (CountableModelClasses T) ≤ Cardinal.aleph0 ∨
      Cardinal.mk (CountableModelClasses T) = Cardinal.continuum
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches the Lean statement. `realizedCompletions T` is the set of complete theories of countable models of T. The condition is that this set is countable, and the conclusion is the same "at most ℵ₀ or exactly 𝔠" count of countable models up to isomorphism. The claim that these are exactly the completions of T, by downward Löwenheim-Skolem, is only commentary. It holds in a countable language, and the formal statement does not depend on it. I found no overclaim.
- **From the wild part: NO.** The Result is the hypothesis restated in a slightly wider form. The step from complete theories to theories with countably many completions is routine bookkeeping. T's countable models split into the countable models of its completions, so the count for T is a sum over countably many completions. A countable sum of terms, each at most ℵ₀ or exactly 𝔠, is again at most ℵ₀ or exactly 𝔠. None of that needs the open part. The submission also proves `reverse`, Result → Hypothesis, since a complete theory has exactly one completion. So the two statements are equivalent, and nothing new about the open problem is gained. It is a restatement with a little extra bookkeeping. The upper bound of 𝔠 for each completion is also not new: it holds outright, because a countable language has at most 𝔠 countable structures up to isomorphism.
- **Novelty: KNOWN as folklore.** My search found no paper that states this exact reduction (to theories with countably many completions). The Wikipedia page notes that the conjecture has variants for incomplete theories. The usual descriptive-set-theory form, the topological Vaught conjecture for L_{ω1ω} sentences, already covers incomplete theories, and it implies this case directly. Morley's theorem (at most ℵ₀, ℵ₁, or 𝔠 countable models) passes from complete theories to incomplete ones by the same counting argument. The reduction is standard, so it is not worth keeping as a result.
- **Search:** "Vaught's conjecture incomplete theory countably many completions equivalent complete theories".

Sources:
- [Vaught conjecture – Wikipedia](https://en.wikipedia.org/wiki/Vaught_conjecture)
- [Vaught conjecture – Encyclopedia of Mathematics](https://encyclopediaofmath.org/wiki/Vaught_conjecture)
- [The number of countable models of first-order theories (arXiv 2508.06854)](https://arxiv.org/html/2508.06854v1)
- [Marker, infinitary logic notes](https://logic.amu.edu.pl/images/1/1f/Markerinfinitary5.pdf)
