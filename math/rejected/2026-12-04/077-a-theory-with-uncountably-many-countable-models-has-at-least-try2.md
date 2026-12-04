# A theory with uncountably many countable models has at least as many as any other

- Hypothesis: #77 Vaught conjecture ([file](../../hypotheses/077-vaught-conjecture.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [077-a-theory-with-uncountably-many-countable-models-has-at-least-try2.lean](077-a-theory-with-uncountably-many-countable-models-has-at-least-try2.lean)

## Result
Take any two complete first-order theories T₁ and T₂, each in a countable language. Suppose T₁ has uncountably many countable models up to isomorphism. Then the isomorphism classes of countable models of T₂ inject into those of T₁. So among complete countable theories, any theory with uncountably many countable models has the largest possible number of them. As a consequence, any two such theories have equally many isomorphism classes of countable models.

## How it follows from the hypothesis
1. Apply the hypothesis to T₁. The count for T₁ is not at most ℵ₀, because the assumption says it is greater than ℵ₀. So the count for T₁ is exactly 2^ℵ₀.
2. Apply the hypothesis to T₂. Either its count is at most ℵ₀, and so at most 2^ℵ₀, or its count is exactly 2^ℵ₀. In both cases the count for T₂ is at most 2^ℵ₀, which is the count for T₁.
3. Two types whose cardinals satisfy #A ≤ #B admit an injection A ↪ B (`Cardinal.le_def`). This gives the embedding of model classes.

## Why the hypothesis is needed
Without the conjecture, ZFC does not exclude a complete theory T₁ with exactly ℵ₁ countable models while 2^ℵ₀ > ℵ₁. ZFC does provide complete countable theories T₂ with 2^ℵ₀ countable models, for example countably many independent unary predicates. With such a T₁ and T₂, there would be no injection from the classes of T₂ into the classes of T₁, so the Result would fail. The Result only uses the fact that every uncountable count equals 2^ℵ₀, and that fact is exactly the open part of Vaught's conjecture. Nothing in ZFC alone is known to make every uncountable count reach the maximum.

```lean
/-- Any complete theory (countable language) with uncountably many countable models,
counted up to isomorphism, has at least as many as any other complete theory in a
countable language: the model classes of the other theory inject into its own. -/
def Result : Prop :=
  ∀ (L₁ : FirstOrder.Language.{0, 0}) [Countable L₁.Symbols] (T₁ : L₁.Theory)
    (L₂ : FirstOrder.Language.{0, 0}) [Countable L₂.Symbols] (T₂ : L₂.Theory),
    T₁.IsComplete → T₂.IsComplete →
    Cardinal.aleph0 < Cardinal.mk (CountableModelClasses T₁) →
    Nonempty (CountableModelClasses T₂ ↪ CountableModelClasses T₁)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Match.** The English claim matches the Lean Result: if T₁ has uncountably many countable models, then the model classes of any T₂ inject into T₁'s. The extra sentence, "any two such theories have equally many", follows directly by applying the Result in both directions and using Schröder–Bernstein, so it adds nothing beyond the Result.

**From the wild part.** The Result is a rewording of the hypothesis, not a new consequence of it.
- **The converse also holds in ZFC.** Take a complete theory T₂ that has 2^ℵ₀ countable models, such as countably many independent unary predicates. If T₁ has uncountably many models, the Result gives 2^ℵ₀ ≤ #T₁. A countable language never has more than 2^ℵ₀ countable models, so #T₁ = 2^ℵ₀. That is exactly Vaught's conjecture.
- **So Result ⇔ Hypothesis in ZFC.** The submission itself admits this: it says the Result "only uses the fact that every uncountable count equals 2^ℵ₀, and that fact is exactly the open part". Under Morley's theorem the count is at most ℵ₀, ℵ₁ or 2^ℵ₀, so the only open case is a theory with ℵ₁ models when CH fails. The Result just restates that this case cannot occur.
- **The derivation adds nothing.** It is: apply the hypothesis to both theories, compare cardinals, then use `Cardinal.le_def`. That is decorative use of the hypothesis.

**Novelty.** Morley's trichotomy and the fact that Vaught's conjecture is equivalent to "uncountable count ⇒ continuum" are standard; see Wikipedia and the 2025 arXiv survey. Phrasing it as "embeds every other theory's model classes" is a trivial repackaging of a known fact.

**Verdict:** don't keep it.

Searches: "Vaught conjecture Morley theorem number of countable models aleph_1 or continuum".

Sources:
- [Vaught conjecture – Wikipedia](https://en.wikipedia.org/wiki/Vaught_conjecture)
- [The number of countable models of first-order theories (arXiv 2508.06854)](https://arxiv.org/html/2508.06854v1)
- [Second-order Morley theorem (arXiv 2401.10454)](https://arxiv.org/pdf/2401.10454)
