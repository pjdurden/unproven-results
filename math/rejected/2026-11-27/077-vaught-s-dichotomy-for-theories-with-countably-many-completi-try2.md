# Vaught's dichotomy for theories with countably many completions

- Hypothesis: #77 Vaught conjecture ([file](../../hypotheses/077-vaught-conjecture.md), [Lean](../../formal/H077.lean))
- Date: 2026-11-27
- Status: REJECTED
- Lean: [077-vaught-s-dichotomy-for-theories-with-countably-many-completi-try2.lean](077-vaught-s-dichotomy-for-theories-with-countably-many-completi-try2.lean)

## Result
Let T be any first-order theory in a countable language. T does not need to be complete or even consistent. Suppose only countably many complete theories occur as the complete theory of some countable model of T. Then the number of countable models of T, counted up to isomorphism, is either at most countable or exactly the continuum.

The hypothesis covers only complete theories. This result extends the dichotomy to every theory whose countable models realize only countably many completions. Two examples are a theory with finitely many complete extensions, and a disjunction of countably many complete theories. The model counts of the completions have to be put together, and the hypothesis does not do that by itself.

## How it follows from the hypothesis
1. **Lifting models.** Suppose T ⊆ S. Every countable model of S is also a countable model of T, with the same carrier and structure. Two models are isomorphic over S exactly when they are isomorphic over T, so lifting gives a well-defined map on isomorphism classes. Isomorphism is an equivalence relation, so this map is injective (`liftModel`, `classMap`, `classMap_injective`).
2. **Completions contain T and are complete.** Let M be a countable model of T. Its complete theory Th(M) contains T. Because M is nonempty, Th(M) is complete (`sub_completeTheory`, `completion_sub`, `completion_isComplete`).
3. **Every model is counted.** M is a countable model of Th(M) (`toCompletionModel`). So the map from the disjoint union over all realized completions S of {classes of S} to {classes of T} is surjective (`sigmaMap_surjective`). This gives #classes(T) ≤ #Σ_S classes(S).
4. **Apply the hypothesis to each completion.** Each realized completion S is complete, so #classes(S) ≤ ℵ₀ or #classes(S) = 𝔠.
5. **Case 1: no completion has 𝔠 classes.** Then every fiber is countable and there are countably many completions. So the disjoint union is countable, and #classes(T) ≤ ℵ₀.
6. **Case 2: some completion S₀ has 𝔠 classes.** By step 1, classes(S₀) injects into classes(T), so 𝔠 ≤ #classes(T). By step 4, every fiber has at most 𝔠 = #classes(S₀) elements, so each fiber embeds into classes(S₀). Together these embeddings inject the disjoint union into (completions) × classes(S₀). That product has size at most ℵ₀ · 𝔠 = 𝔠. With step 3 this gives #classes(T) ≤ 𝔠, so the count is exactly 𝔠.

## Why the hypothesis is needed
If a single realized completion had exactly ℵ₁ countable models while 𝔠 > ℵ₁, then T would have exactly ℵ₁ countable models. That would break the dichotomy, and nothing in ZFC is known to exclude it. The hypothesis is used in two places:
- In Case 1, it rules out uncountable fibers below 𝔠.
- In Case 2, it bounds every fiber by 𝔠 = #classes(S₀). Without that bound, the countable union could exceed 𝔠, or could fail to be comparable to the fiber S₀.

The rest of the argument is model theory and cardinal arithmetic:
- splitting the countable models of T by their complete theories;
- the injective lifting map;
- the bound ℵ₀ · 𝔠 = 𝔠.

```lean
open FirstOrder FirstOrder.Language

/-- The complete theories realized by countable models of `T`. -/
def countableCompletions {L : FirstOrder.Language.{0, 0}} (T : L.Theory) : Set L.Theory :=
  {S | ∃ M : CountableModel T, S = L.completeTheory M.1}

/-- Vaught's dichotomy for an arbitrary theory whose countable models realize only
countably many complete theories. -/
def Result : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory),
    (countableCompletions T).Countable →
      Cardinal.mk (CountableModelClasses T) ≤ Cardinal.aleph0 ∨
      Cardinal.mk (CountableModelClasses T) = Cardinal.continuum
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim matches the Lean `Result`. Both cover any theory `T`, with no completeness or consistency required, in a countable language. Both assume that only countably many complete theories occur as `Th(M)` for some countable model `M` of `T`. Both conclude that the number of isomorphism classes of countable models is either at most ℵ₀ or exactly 𝔠. Both also count models the same way: `ModelType` carriers are nonempty and live in `Type 0`, and the same convention is used on both sides. The English does not claim more than the Lean states.
- **Why FROM_WILD is NO: the result is just the hypothesis restated.** The hypothesis is used in an essential way, and the result cannot be proved in ZFC without it. But the two statements are equivalent:
  - Take a complete `T`. All of its models have the same complete theory, so `countableCompletions T` has at most one element and is countable. `Result` then gives `Hypothesis` back exactly.
  - So `Result` follows from `Hypothesis` and also implies it. Its only addition is a routine reduction: split the countable models by their completion, apply the hypothesis to each piece, and use ℵ₀·𝔠 = 𝔠.
  - Vaught's conjecture is routinely stated for any countable first-order theory, not only complete ones, and the two forms are treated as interchangeable. The survey arXiv:2011.03923 phrases it as "the number of countable models of a first-order theory is either countable or continuum". The general form follows from the complete form plus the perfect-set property for the closed set of completions. This result proves a weaker version of that standard reduction, because it assumes the number of completions is countable.
  - The "Why the hypothesis is needed" section is right that a completion with exactly ℵ₁ countable models (possible only if 𝔠 > ℵ₁) would break the result. But that only confirms the result is the hypothesis itself, lightly repackaged. It does not make the result a new consequence of the conjecture.
- **Novelty.** This is folklore: the complete and arbitrary-theory forms of Vaught's conjecture are standardly treated as equivalent. My search turned up the usual statements of the conjecture and of Morley's theorem (the count is ≤ ℵ₁ or exactly 𝔠). I found nothing presenting this extension as a new result, and nothing beyond what is already part of how the conjecture is formulated.
- **Verdict.** Not worth keeping. It is the hypothesis wrapped in standard bookkeeping.

Sources:
- [Wikipedia: Vaught conjecture](https://en.wikipedia.org/wiki/Vaught_conjecture)
- [arXiv:2011.03923 (Scott complexity survey, which states the conjecture for first-order theories in general)](https://arxiv.org/pdf/2011.03923)
- [Kearnes notes on Vaught/Morley](https://math.colorado.edu/~kearnes/Teaching/Courses/S20/vaught2.pdf.gz)
- [arXiv:1304.0883](https://pdf.arxiv.org/pdf/1304.0883)
