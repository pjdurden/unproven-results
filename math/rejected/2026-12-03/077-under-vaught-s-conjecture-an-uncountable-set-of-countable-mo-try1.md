# Under Vaught's conjecture, an uncountable set of countable models is in bijection with its own ℕ-indexed sequences

- Hypothesis: #77 Vaught conjecture ([file](../../hypotheses/077-vaught-conjecture.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [077-under-vaught-s-conjecture-an-uncountable-set-of-countable-mo-try1.lean](077-under-vaught-s-conjecture-an-uncountable-set-of-countable-mo-try1.lean)

## Result
Let T be a complete first-order theory in a countable language, and suppose T has uncountably many countable models up to isomorphism. Then the set of isomorphism classes of countable models of T is in bijection with the set of all sequences (indexed by ℕ) of such classes. In cardinal terms, if κ is the number of countable models and κ is uncountable, then κ^ℵ₀ = κ.

## How it follows from the hypothesis
1. Fix a countable language L, a complete theory T, and write X for the type of isomorphism classes of countable models of T. Assume X is not countable.
2. Apply the hypothesis to T. It says either #X ≤ ℵ₀ or #X = 𝔠.
3. If #X ≤ ℵ₀, then X is countable (`Cardinal.mk_le_aleph0_iff`). That contradicts the assumption, so this case cannot happen.
4. So #X = 𝔠. The cardinality of ℕ → X is #X^ℵ₀ (`Cardinal.mk_arrow`, `Cardinal.mk_nat`, after the universe lifts are removed), which here is 𝔠^ℵ₀.
5. Mathlib proves 𝔠^ℵ₀ = 𝔠 (`Cardinal.continuum_power_aleph0`). So #X = #(ℕ → X), and `Cardinal.eq` turns this equality of cardinals into a bijection X ≃ (ℕ → X).

## Why the hypothesis is needed
Without Vaught's conjecture, Morley's theorem only says an uncountable number of countable models is ℵ₁ or 𝔠. If the continuum hypothesis fails and some complete theory had exactly ℵ₁ countable models, then κ = ℵ₁ and κ^ℵ₀ = ℵ₁^ℵ₀ = 𝔠 > ℵ₁, so the bijection would not exist. So the result holds only for theories that obey the dichotomy; the hypothesis is what rules out a count strictly between ℵ₀ and 𝔠. The uncountability assumption is needed too: a finite count of at least 2, or a count of ℵ₀, gives a sequence space of size 𝔠, which is strictly larger.

```lean
/-- If a complete theory in a countable language has uncountably many countable models
up to isomorphism, then its isomorphism classes are in bijection with the
ℕ-indexed sequences of such classes. -/
def Result : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory),
    T.IsComplete → ¬ Countable (CountableModelClasses T) →
      Nonempty (CountableModelClasses T ≃ (ℕ → CountableModelClasses T))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Not worth keeping. The Result is just Vaught's conjecture said a different way.

- **Match.** The English claim matches the Lean `Result`: an uncountable X gives X ≃ (ℕ → X), which is the same as saying κ^ℵ₀ = κ for uncountable κ. It claims nothing extra.

- **The Result is equivalent to the hypothesis, with no extra input.** Known ZFC facts already give κ ≤ 𝔠, because there are only continuum many countable structures in a countable language. If κ^ℵ₀ = κ and κ ≥ 2, then κ = κ^ℵ₀ ≥ 2^ℵ₀ = 𝔠, so κ = 𝔠. So the Result implies that every uncountable κ equals 𝔠. That is Vaught's conjecture, and the converse is the two-line proof given. This doesn't even need Morley's theorem. The "Why the hypothesis is needed" section is correct, but it actually shows that the Result and the hypothesis are the same statement. The only new ingredient is the standard identity 𝔠^ℵ₀ = 𝔠. The hypothesis is used in its exact "≤ ℵ₀ or = 𝔠" form, so the wild content is passed straight through, not used to get anything new.

- **Novelty.** The search turned up nothing stating the κ^ℵ₀ = κ form. I'm still marking it KNOWN, because the equivalence is an elementary cardinal-arithmetic rewrite of the conjecture and adds nothing mathematically. One search, query: "Vaught conjecture number of countable models κ^ℵ0 = κ equivalent continuum Morley ℵ1". The results covered Morley's ℵ₁ theorem and the standard statement of the conjecture, which is that uncountably many countable models implies continuum many.

- **Lean side note.** Under the continuum hypothesis both statements are trivially true. Without it, both say the same thing. Either way the Result has no content beyond the hypothesis.

Sources:
- [Vaught conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Vaught_conjecture)
- [Laskowski, Vaught's conjecture notes (UMD)](https://www.math.umd.edu/~laskow/Pubs/Vaught2.pdf)
- [Marker, infinitary logic notes](https://logic.amu.edu.pl/images/1/1f/Markerinfinitary5.pdf)
