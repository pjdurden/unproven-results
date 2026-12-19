# Every complete countable theory with uncountably many countable models has the same number of them

- Hypothesis: #77 Vaught conjecture ([file](../../hypotheses/077-vaught-conjecture.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [077-every-complete-countable-theory-with-uncountably-many-counta-try1.lean](077-every-complete-countable-theory-with-uncountably-many-counta-try1.lean)

## Result
Take two complete first-order theories T₁ and T₂, in countable languages L₁ and L₂ that may be completely different. Suppose each has uncountably many countable models up to isomorphism. Then the two collections of isomorphism classes are in bijection. Put another way, "uncountably many countable models" is one single cardinal, the same for every theory and every language.

## How it follows from the hypothesis
1. Apply the hypothesis to T₁. It says the number of isomorphism classes of countable models of T₁ is at most ℵ₀, or exactly the continuum.
2. In Mathlib, a type has cardinality at most ℵ₀ exactly when it is countable (`Cardinal.mk_le_aleph0_iff`). We assumed T₁ has uncountably many classes, so the first case is impossible. That leaves cardinality exactly the continuum.
3. The same argument for T₂ gives cardinality exactly the continuum for its classes too.
4. Both collections of classes live in `Type 1`. They now have the same cardinality, so `Cardinal.eq` turns the equality of cardinals into a bijection between them.

## Why the hypothesis is needed
Without Vaught's conjecture, ZFC gives no reason why uncountable model counts should agree. Suppose the continuum hypothesis fails. Then one theory could have exactly ℵ₁ countable models while another has continuum many, and the two classes could not be put in bijection. That case is exactly what the conjecture rules out. Theories with continuum many countable models are known to exist. So the result just says that every uncountable count of countable models equals that one value, and stating it needs the full strength of the conjecture's two-option form. The proof is written to compile but has not been checked by Lean here.

```lean
/-- Any two complete theories in countable languages that both have uncountably
many countable models (up to isomorphism) have equinumerous sets of
isomorphism classes of countable models. -/
def Result : Prop :=
  ∀ (L₁ L₂ : FirstOrder.Language.{0, 0}) [Countable L₁.Symbols] [Countable L₂.Symbols]
    (T₁ : L₁.Theory) (T₂ : L₂.Theory),
    T₁.IsComplete → T₂.IsComplete →
    ¬ Countable (CountableModelClasses T₁) →
    ¬ Countable (CountableModelClasses T₂) →
    Nonempty (CountableModelClasses T₁ ≃ CountableModelClasses T₂)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: This should not be kept. Result is not a new consequence of Vaught's conjecture. It is the conjecture itself, restated as "all uncountable counts of countable models are the same".

- **Match:** "Every complete countable theory with uncountably many countable models has the same number of them" is the same claim as Result, which asks for a bijection between the isomorphism classes for any two such theories. The "Why the hypothesis is needed" section adds commentary that isn't part of the claim. It also says the proof "has not been checked by Lean here", which contradicts the premise that Lean checked it. That doesn't affect the match.
- **Why it doesn't rest on the wild part:** Morley's theorem (ZFC, 1970) already says that if a countable theory T has uncountably many countable models, then it has exactly ℵ₁ or exactly 2^ℵ₀ of them. Some complete countable theories are known to have 2^ℵ₀ countable models, for example the theory of countably many independent unary predicates. Given those two facts, Result implies that no complete countable theory has exactly ℵ₁ countable models when CH fails, and that is exactly Vaught's conjecture. In the other direction, Vaught's conjecture gives Result immediately. So in ZFC, Result is equivalent to the hypothesis, just reworded as "the uncountable count is the same number for every theory". The derivation only uses the hypothesis to rule out one case and then applies `Cardinal.eq`. Under CH, Result holds outright by Morley's theorem. The English text's own justification ("one theory could have exactly ℵ₁ … that case is exactly what the conjecture rules out") admits that Result is just the conjecture.
- **Novelty:** It's known. Morley's dichotomy (ℵ₁ or 2^ℵ₀) is the standard background, and saying "no theory has exactly ℵ₁ countable models" is the usual way to state Vaught's conjecture. I searched for "Morley theorem number of countable models aleph_1 or continuum Vaught conjecture equivalent". The search turned up a preprint, ["A counterexample to Vaught's Conjecture for L_{ω₁,ω}"](https://arxiv.org/pdf/2610.15217). I didn't check its status, and it concerns L_{ω₁,ω} rather than first-order logic, so it doesn't change this verdict.

Sources:
- [Encyclopedia of Mathematics: Vaught conjecture](https://encyclopediaofmath.org/wiki/Vaught_conjecture)
- [Morley's theorem and Vaught's conjecture via Algebraic logic (arXiv 1811.02472)](https://arxiv.org/abs/1811.02472)
- [The number of countable models of first-order theories (arXiv 2508.06854)](https://arxiv.org/pdf/2508.06854)
- [Second-order Morley's theorem without large cardinals (arXiv 2401.10454)](https://arxiv.org/pdf/2401.10454)
- [Scott complexity survey (arXiv 2011.03923)](https://arxiv.org/pdf/2011.03923)
- [A counterexample to Vaught's Conjecture for L_{ω₁,ω} (arXiv 2610.15217)](https://arxiv.org/pdf/2610.15217)
