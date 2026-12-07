# Vaught's dichotomy for complete theories extends to all countable theories

- Hypothesis: #77 Vaught conjecture ([file](../../hypotheses/077-vaught-conjecture.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [077-vaught-s-dichotomy-for-complete-theories-extends-to-all-coun-try2.lean](077-vaught-s-dichotomy-for-complete-theories-extends-to-all-coun-try2.lean)

## Result

Take any first-order theory T in a countable language. T does not have to be complete. Then, counted up to isomorphism, T has either at most countably many countable models or exactly continuum many.

Vaught's conjecture only covers complete theories. A theory that is not complete can have uncountably many completions, so its countable models can fall into uncountably many separate families. The Result says that even then, the total count never lands strictly between ℵ₀ and 2^ℵ₀.

## How it follows from the hypothesis

1. **Counting sentences and theories.** A countable language has at most ℵ₀ sentences (`BoundedFormula.card_le`). So there are at most 2^ℵ₀ = 𝔠 theories in the language.
2. **Sorting models by their complete theory.** Fix a set S of theories that contains Th(M) for every countable model M of T. Define a map from the disjoint union over U in S of (isomorphism classes of countable models of U) to (isomorphism classes of countable models of T):
   - a class [M] goes to [M] when M ⊨ T;
   - otherwise it goes to a fixed default class.

   The map is well defined because isomorphic structures satisfy the same sentences. It is onto, because [M] is the image of M viewed as a model of Th(M).
3. **Upper bound, using the hypothesis.** Let S be the set of all complete theories. The hypothesis bounds each fibre by 𝔠, and step 1 bounds the number of indices by 𝔠. So #classes(T) ≤ 𝔠·𝔠 = 𝔠.
4. **Larger theories have no more models.** If T ⊆ U, every countable model of U is a countable model of T, and distinct isomorphism classes stay distinct. So #classes(U) ≤ #classes(T).
5. **A closed set in a Polish space.** Send [M] to the 0/1 indicator of Th(M) in ℕ^Sentences. The image is exactly the set K of functions f such that:
   - f takes only the values 0 and 1;
   - f is 1 on every sentence of T;
   - for every φ, f is 1 on φ or on ¬φ;
   - every finite set on which f is 1 has a model.

   Each condition looks at only finitely many coordinates at a time, so K is closed. Every point of K comes from a countable model, by compactness and downward Löwenheim–Skolem.
6. **Lower bound when K is uncountable.** K is a closed uncountable subset of a Polish space, so the perfect set theorem gives an injection of 2^ℕ into K. Lifting it through the map in step 5 gives #classes(T) ≥ 𝔠.
7. **Lower bound when K is countable.** Then T has only countably many completions Th(M). If each had at most countably many countable models, step 2 would make classes(T) countable. So some completion U has uncountably many countable models. The hypothesis gives #classes(U) = 𝔠, and step 4 gives 𝔠 ≤ #classes(T).
8. **Conclusion.** If #classes(T) is not at most ℵ₀, steps 3, 6 and 7 give #classes(T) = 𝔠.

## Why the hypothesis is needed

The hypothesis is used twice:
- in step 3, to bound the count for each complete theory by 𝔠;
- in step 7, to get the value 𝔠 for the completion with uncountably many models.

The Result contains Vaught's conjecture as the special case where T is complete, and `reverse` proves this. So the Result is exactly as hard as the conjecture, which is open, and it cannot be proved without the hypothesis. What is new is that completeness can be dropped. Dropping it uses compactness, downward Löwenheim–Skolem, and the perfect set theorem on the closed space of completions.

```lean
open FirstOrder FirstOrder.Language in
/-- Every countable first-order theory, complete or not, has at most countably many or
exactly continuum many countable models up to isomorphism. -/
def Result : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory),
    Cardinal.mk (CountableModelClasses T) ≤ Cardinal.aleph0 ∨
    Cardinal.mk (CountableModelClasses T) = Cardinal.continuum
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim says the same thing as Result. Every countable first-order theory, complete or not, has at most ℵ₀ or exactly 𝔠 countable models up to isomorphism. Nothing extra is claimed. An inconsistent T has 0 models, which falls under ≤ℵ₀, so that edge case is fine.
- **FROM_WILD: NO.** Result is just Vaught's conjecture with "complete" removed, and the write-up admits it is equivalent to the hypothesis (`reverse` gets it back as the T-complete case). So it is a restatement, not a consequence. Going from complete theories to all countable theories is a standard folklore reduction:
  - The completions of T form a closed subset of Cantor space.
  - If there are uncountably many completions, the perfect set theorem gives continuum many completions, and so continuum many models.
  - If there are only countably many, you sum the counts over the completions.
  
  This is why Vaught's conjecture is often stated for arbitrary countable theories, or even for L_{ω₁ω} sentences, as in Steel's perfect-set form. Morley's ≤ℵ₁-or-𝔠 theorem is also proved for arbitrary countable theories. The hypothesis is needed, but only to carry the same open statement over to a trivially wider class. Nothing new rests on the wild part.
- **NOVELTY: KNOWN.** The perfect-set form, the "scattered theory" formulation and Morley's theorem all treat the conjecture for general countable theories or sentences. Wikipedia itself states it only for complete theories and does not discuss the equivalence. I did not find a paper that names this exact reduction, but it is standard folklore.
- **Verdict: not worth keeping.** It is a restatement that is equivalent to the hypothesis, and the reduction is routine and known.

Sources:
- [Wikipedia: Vaught conjecture](https://en.wikipedia.org/wiki/Vaught_conjecture)
- [Encyclopedia of Math: Vaught conjecture](https://encyclopediaofmath.org/wiki/Vaught_conjecture)
- [Morley's theorem and Vaught's conjecture via algebraic logic (arXiv 1811.02472)](https://arxiv.org/pdf/1811.02472)
- [Scott complexity survey (arXiv 2011.03923)](https://arxiv.org/pdf/2011.03923)
- [Strong reducibilities and set theory (arXiv 2408.17393)](https://arxiv.org/pdf/2408.17393)
