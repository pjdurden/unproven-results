# Vaught's conjecture extends to incomplete theories: countably many, continuum many, or as many models as completions

- Hypothesis: #77 Vaught conjecture ([file](../../hypotheses/077-vaught-conjecture.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [077-vaught-s-conjecture-extends-to-incomplete-theories-countably-try2.lean](077-vaught-s-conjecture-extends-to-incomplete-theories-countably-try2.lean)

## Result

Let T be any first-order theory in a countable language. T does not need to be complete. Count the countable models of T up to isomorphism. The count is one of these three:

- at most ℵ₀,
- exactly 2^ℵ₀, or
- exactly the number of completions of T that have a countable model. These are the theories Th(M), where M ranges over the countable models of T.

The hypothesis covers only complete theories. This result covers every countable theory, including theories with many completions, where Vaught's dichotomy says nothing directly.

## How it follows from the hypothesis

1. **Complete theory map (`thy`, `thyQ`).** Send each countable model M of T to its complete theory Th(M). Isomorphic structures satisfy the same sentences, so this gives a well-defined map `thyQ` from isomorphism classes of models of T to theories. Every value of this map lies in `completionsOf T`.
2. **Each fibre is the set of model classes of one completion (`fiber_card`).** Fix a countable model M and let S = Th(M).
   - Every countable model N of S is also a model of T, because T ⊆ S (`model_of_thy`).
   - Th(N) = S, because S is complete. If N ⊨ φ but φ ∉ S, then ¬φ ∈ S, which is impossible (`thy_eq_of_model`).
   - A model of S, viewed as a model of T, keeps the same carrier and structure, so isomorphism means the same thing on both sides (`liftQ`).
   - The resulting map is injective, by exactness of the quotient by the isomorphism equivalence relation (`quot_exact`).
   - The map is surjective onto the fibre of `thyQ` over S (`toFiber_surj`).
   - So the fibre over Th(M) is in bijection with the isomorphism classes of countable models of Th(M).
3. **Apply the hypothesis to each fibre (`vc_thy`).** Th(M) is complete (`completeTheory.isComplete`). By the hypothesis, every fibre has size at most ℵ₀ or exactly 2^ℵ₀.
4. **Fibre bound (`my_mul_bound`, `fiber_bound`).** If every fibre of a map f : A → B has size at most c, then |A| ≤ |B|·c. Each fibre of the maps used below lies inside a fibre from step 2 (`fiber_le_thy`).
5. **Size of the index set (`sentence_card`, `theory_card`).** The language is countable, so there are at most ℵ₀ sentences. So there are at most 2^ℵ₀ theories.
6. **Case 1: some fibre has size 2^ℵ₀.** Then the count is at least 2^ℵ₀. Steps 3 to 5 bound it above by 2^ℵ₀ · 2^ℵ₀ = 2^ℵ₀.
7. **Case 2: every fibre is countable.** Let N be the number of completions. The map from classes onto `completionsOf T` is surjective, so the count is at least N. Step 4 bounds it above by N·ℵ₀.
   - If N ≤ ℵ₀, the count is at most ℵ₀.
   - Otherwise N·ℵ₀ = N, so the count equals N.

## Why the hypothesis is needed

If T is complete, all its countable models have the same complete theory. Then `completionsOf T` has exactly one element, and the third alternative says the count is 1. So for complete theories, Result says exactly what Vaught's conjecture says, and proving Result outright would settle that open problem.

Without the hypothesis, the argument fails at step 3. Suppose 2^ℵ₀ > ℵ₁ and some completion has exactly ℵ₁ countable models. Then the count for that theory fits none of the three alternatives.

The hypothesis is applied once to each completion. Steps 4 to 7 then combine up to 2^ℵ₀ separate applications into a single count for the whole theory.

```lean
open FirstOrder FirstOrder.Language in
/-- The complete theories of the countable models of `T`: the completions of `T`
that have a countable model. -/
def completionsOf {L : FirstOrder.Language.{0, 0}} (T : L.Theory) : Set L.Theory :=
  Set.range (fun M : CountableModel T => L.completeTheory M.1)

/-- For every countable theory (not necessarily complete), the number of countable
models up to isomorphism is countable, or continuum, or exactly the number of its
completions having a countable model. -/
def Result : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory),
    Cardinal.mk (CountableModelClasses T) ≤ Cardinal.aleph0 ∨
    Cardinal.mk (CountableModelClasses T) = Cardinal.continuum ∨
    Cardinal.mk (CountableModelClasses T) = Cardinal.lift.{1} (Cardinal.mk (completionsOf T))
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **The third alternative can never happen on its own.** A complete theory extending T is the same thing as a point in the closed subset [T] of the Stone space of sentences, which is a Cantor-type Polish space. Every consistent complete theory in a countable language has a countable model (Löwenheim–Skolem), so `completionsOf T` is exactly that closed set. By Cantor–Bendixson, a closed subset of a Polish space has at most ℵ₀ or exactly 2^ℵ₀ points. So "count = number of completions" always reduces to one of the first two cases. Result is really just "every countable theory has ≤ℵ₀ or exactly 2^ℵ₀ countable models," with a filler third case added.
- **MATCH fails.** The English presents the third case as a real third option. It says the result applies "where Vaught's dichotomy says nothing directly." That overstates what Result says: formally the third case adds nothing.
- **FROM_WILD fails.** Result implies the Hypothesis: for a complete T there is one completion, so the third case reduces to the first. The Hypothesis implies Result by a routine sum over the completions, using the fact above. So Result is just the Hypothesis restated. The step from complete to arbitrary countable theories is a standard folklore remark (the count is a sum over a set of completions that is either countable or of size continuum). It says nothing new about the wild part, which is exactly ℵ₁ models when CH fails.
- **Novelty.** Equivalent forms of Vaught's conjecture are well catalogued. Extending it to incomplete theories is a folklore textbook-level observation, and the search turned up nothing that presents it as a separate result. One standard search was enough given the Cantor–Bendixson argument.
- **Verdict:** not worth keeping.

Sources:
- [Vaught conjecture – Wikipedia](https://en.wikipedia.org/wiki/Vaught_conjecture)
- [The number of countable models of first-order theories (arXiv 2508.06854)](https://arxiv.org/html/2508.06854v1)
- [MathWorld: Vaught's Conjecture](https://mathworld.wolfram.com/VaughtsConjecture.html)
- [A computability theoretic equivalent to Vaught's conjecture (arXiv 1206.5682)](https://arxiv.org/pdf/1206.5682)
