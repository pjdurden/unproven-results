# Complete theories with uncountably many countable models all have the same number of them

- Hypothesis: #77 Vaught conjecture ([file](../../hypotheses/077-vaught-conjecture.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [077-complete-theories-with-uncountably-many-countable-models-all-try1.lean](077-complete-theories-with-uncountably-many-countable-models-all-try1.lean)

## Result
Take any two complete first-order theories T and T' in countable languages (the languages may differ). Suppose each has uncountably many countable models up to isomorphism. Then there is a bijection between the isomorphism classes of countable models of T and those of T'. So above the countable range there is only one possible count, and every theory that reaches it reaches it in exactly the same way.

## How it follows from the hypothesis
1. Apply the hypothesis to T. The number of isomorphism classes of countable models of T is either at most ℵ₀ or exactly 𝔠.
2. A cardinal at most ℵ₀ belongs to a countable type (`Cardinal.mk_le_aleph0_iff`). T is assumed to have uncountably many classes, so the first case is ruled out and the count for T is 𝔠.
3. Steps 1 and 2 applied to T' show that the count for T' is also 𝔠.
4. The two cardinalities are equal. Both quotient types live in `Type 1`, so `Cardinal.eq` turns that equality into an explicit equivalence between the two sets of isomorphism classes.

## Why the hypothesis is needed
In ZFC alone, the most that is known is Morley's theorem: the number of countable models is at most ℵ₀, exactly ℵ₁, or exactly 𝔠. If CH fails, one complete theory could have ℵ₁ countable models while another has 𝔠, and then no bijection between their model classes would exist. Mathlib does not even contain Morley's theorem. Nothing in Mathlib rules out uncountable counts strictly between ℵ₀ and 𝔠, or two theories with different uncountable counts. The hypothesis is the only thing that collapses every uncountable count to a single value, and that collapse is exactly what makes any two such classifications equinumerous.

```lean
open FirstOrder FirstOrder.Language in
/-- Any two complete countable theories with uncountably many countable models
(up to isomorphism) have equinumerous sets of isomorphism classes of countable models. -/
def Result : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory)
    (L' : FirstOrder.Language.{0, 0}) [Countable L'.Symbols] (T' : L'.Theory),
    T.IsComplete → T'.IsComplete →
    ¬ Countable (CountableModelClasses T) →
    ¬ Countable (CountableModelClasses T') →
    Nonempty (CountableModelClasses T ≃ CountableModelClasses T')
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says what Result says: two complete theories in countable languages, each with uncountably many countable models up to isomorphism, have isomorphism-class sets in bijection. "Reaches it in exactly the same way" is just colour for the bijection and adds nothing. The Lean setup is sensible. Models live in `Type 0` with a `Countable` condition, they are compared by `≃[L]`, and the quotient sits in `Type 1`. `Cardinal.continuum` is 2^ℵ₀. I see no encoding trick that makes it vacuous.
- **Not from the wild part: this is a restatement.** By Morley's theorem (ZFC), a complete countable theory with uncountably many countable models has exactly ℵ₁ or exactly 2^ℵ₀ of them. ZFC also gives complete countable theories with exactly 2^ℵ₀ countable models, for example the theory of countably many independent unary predicates. So "every uncountable count is the same" is equivalent in ZFC to Vaught's conjecture:
  - VC ⇒ Result: this is the Lean proof.
  - Result ⇒ VC: any theory with ℵ₁ models would have to match the 2^ℵ₀ example, so ℵ₁ = 2^ℵ₀ and the conjecture holds trivially.

  Result is therefore Vaught's conjecture again, in a "the uncountable count is unique" form. It is not a new consequence. The derivation itself is trivial: both counts are forced to be 𝔠, and `Cardinal.eq` turns that into a bijection. The writeup's line that "nothing rules out counts strictly between ℵ₀ and 𝔠" describes a gap in Mathlib, not the state of the mathematics. Morley's theorem already rules out every count except ℵ₁. Also, under CH, Result is a ZFC theorem, so the hypothesis only matters under ¬CH, which is exactly where the conjecture is known to be equivalent to this.
- **Novelty.** Morley's trichotomy and "VC is trivial under CH; the only open case is exactly ℵ₁ models when CH fails" are textbook, and Result is just that open case. Search: "Vaught conjecture Morley theorem number of countable models aleph_1 or continuum equivalent formulation". The Wikipedia article and the arXiv surveys state the trichotomy and the reduction directly.
- **Verdict:** not worth keeping. It is the conjecture again, derived by a one-line cardinal computation.

Sources:
- [Vaught conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Vaught_conjecture)
- [A computability theoretic equivalent to Vaught's conjecture (arXiv 1206.5682)](https://arxiv.org/abs/1206.5682v2)
- [The number of countable models of first-order theories (arXiv 2508.06854)](https://arxiv.org/html/2508.06854v1)
- [Distinguishing Models by Formulas and the Number of Countable Models (arXiv 1301.0994)](https://arxiv.org/abs/1301.0994)
