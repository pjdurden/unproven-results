# Vaught's dichotomy for all theories in a countable language

- Hypothesis: #77 Vaught conjecture ([file](../../hypotheses/077-vaught-conjecture.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [077-vaught-s-dichotomy-for-all-theories-in-a-countable-language-try2.lean](077-vaught-s-dichotomy-for-all-theories-in-a-countable-language-try2.lean)

## Result

Take any first-order theory T in a countable language. T need not be complete or even consistent. Count its countable models up to isomorphism, finite models included. That number is either at most ℵ₀ or exactly 𝔠 = 2^ℵ₀.

The converse is also proved, as `reverse`: restricting the Result to complete theories gives back the Hypothesis. So the two are equivalent.

## How it follows from the hypothesis

1. **The space of patterns.** Mathlib's `BoundedFormula.card_le` shows there are only countably many sentences. So X = (Sentence → ℕ) is a Polish space, and #X ≤ 𝔠.
2. **The pattern of a model.** The pattern of M sends φ to 1 if M ⊨ φ and to 0 otherwise. Isomorphic structures satisfy the same sentences, so the pattern is well defined on isomorphism classes (`patQ`).
3. **The fibre theory.** For f in X, let T_f = T ∪ {sel f φ}, where sel f φ is φ if f φ = 1 and ¬φ otherwise.
   - Every model of T_f is a model of T.
   - When f takes only the values 0 and 1, every model of T_f has pattern f (`pattern_eq_of_model`).
   - Every model of T is a model of T_(its own pattern) (`model_Tf_pattern`).
   - If T_f is satisfiable, it is complete (`Tf_complete`).
4. **Splitting into fibres.** Let D be the set of {0,1}-valued f for which T_f is satisfiable.
   - The map from classes of T_f to classes of T is injective (`incl_injective`).
   - Every class of T arises this way, with f equal to its pattern (`incl_surj`).
   - So the classes of T inject into Σ_{f ∈ D} classes(T_f), and each classes(T_f) injects back into the classes of T.
5. **D is closed.** This is compactness. Any finite part of T_f is contained in T_g for every g in some open neighbourhood of f (`isClosed_sat`, `isClosed_Dset`).
6. **Countable models exist.** By downward Löwenheim–Skolem, each T_f with f in D has a countable model (`cm`). That model's pattern is f, so D injects into the classes of T.
7. **Applying the hypothesis.** For f in D, T_f is complete. So by the Hypothesis it has either at most ℵ₀ classes or exactly 𝔠 classes.
8. **Case analysis.**
   - If D is countable and every fibre is countable, then T has at most ℵ₀ classes.
   - Otherwise the count is at least 𝔠, for one of two reasons:
     - some fibre has exactly 𝔠 classes, and that fibre injects into the classes of T; or
     - D is an uncountable closed set in a Polish space. The perfect set theorem then embeds 2^ℕ into D, and step 6 carries that into the classes of T.
   - The upper bound holds in every case: #D · 𝔠 ≤ 𝔠 · 𝔠 = 𝔠.

## Why the hypothesis is needed

For complete T, the Result says exactly what the Hypothesis says (`reverse`). So proving the Result without the Hypothesis would settle Vaught's conjecture, which is open.

Getting from complete theories to arbitrary ones also takes real work. An incomplete theory can have uncountably many completions. Compactness and the perfect set theorem show that the number of completions cannot lie strictly between ℵ₀ and 𝔠. Gluing the complete pieces back together then needs Löwenheim–Skolem and the bound #D · 𝔠 = 𝔠.

```lean
open FirstOrder FirstOrder.Language

/-- Vaught's dichotomy for arbitrary (not necessarily complete or consistent) theories in a
countable language: the number of countable models up to isomorphism is either at most
countable or exactly the continuum. -/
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
- **MATCH:** The English matches the Lean `Result`. It covers any theory T in a countable language with `Symbols` in `Type 0`, with no completeness or consistency assumption. The count is of countable models up to isomorphism, and finite models are included because `Countable` covers them. The conclusion is ≤ ℵ₀ or exactly 𝔠. An inconsistent T has 0 classes, which falls under ≤ ℵ₀, so that case is harmless. The `reverse` direction mentioned in the English is a side remark, not part of `Result`.
- **FROM_WILD:** NO. By the submission's own account, `Result` is equivalent to `Hypothesis`: restricting `Result` to complete T gives the Hypothesis back exactly. So the result is Vaught's conjecture stated for a slightly larger class of theories, not a new consequence of it. Going from complete theories to arbitrary ones uses only standard tools: compactness, the fact that the space of completions is closed in a Polish space, the perfect set theorem, downward Löwenheim–Skolem, and the bound 𝔠·𝔠 = 𝔠. That extension is routine folklore. Vaught's conjecture is routinely stated for arbitrary countable theories, and even for L_{ω₁ω} sentences or Borel isomorphism-invariant classes; Morley's ℵ₀/ℵ₁/𝔠 theorem is proved at that level of generality too. The Hypothesis is applied once per fibre to get the obvious conclusion. This is a restatement, and the "If true" consequence listed in the hypothesis is no stronger.
- **NOVELTY:** One web search found nothing specifically on this reduction. The broader literature treats Vaught's conjecture in more general settings than complete first-order theories (L_{ω₁ω}, Steel's and Becker–Kechris's topological forms), which already contain this statement. Calling it KNOWN rests on that general literature and on standard textbook treatment, not on a specific paper I found. Searched: "Vaught's conjecture incomplete theories equivalent complete theories reduction number of countable models".
- **Verdict:** Not worth keeping. It is the same conjecture with a routine change of scope.

Sources:
- [Vaught conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Vaught_conjecture)
- [The number of countable models of first-order theories (arXiv 2508.06854)](https://arxiv.org/abs/2508.06854)
- [A computability theoretic equivalent to Vaught's conjecture (arXiv 1206.5682)](https://arxiv.org/pdf/1206.5682)
- [Distinguishing Models by Formulas and the Number of Countable Models (arXiv 1301.0994)](https://arxiv.org/pdf/1301.0994)
