# Under Vaught's conjecture, all complete theories with uncountably many countable models have the same number of them, and the reals embed into each count

- Hypothesis: #77 Vaught conjecture ([file](../../hypotheses/077-vaught-conjecture.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [077-under-vaught-s-conjecture-all-complete-theories-with-uncount-try1.lean](077-under-vaught-s-conjecture-all-complete-theories-with-uncount-try1.lean)

## Result
Take any two complete first-order theories T₁ and T₂ in countable languages, and suppose each has uncountably many countable models up to isomorphism. Then:

1. There is a bijection between the isomorphism classes of countable models of T₁ and those of T₂. So all such theories have exactly the same number of countable models, whatever their languages.
2. The power set of ℕ (a copy of the continuum) injects into the isomorphism classes of countable models of T₁.

In ZFC alone, Morley's theorem only says such a count is ℵ₁ or 2^ℵ₀. If CH fails, one theory could have ℵ₁ models and another 2^ℵ₀, and then no such bijection or embedding would exist.

## How it follows from the hypothesis
1. Let T be complete in a countable language with uncountably many countable models. The hypothesis says the count is at most ℵ₀ or exactly 𝔠. The bound "at most ℵ₀" would make the classes countable (`Cardinal.mk_le_aleph0_iff`), which contradicts the assumption. So the count equals 𝔠.
2. Apply step 1 to T₁ and to T₂. Both counts equal 𝔠, so they are equal. Two types in the same universe with equal cardinality are in bijection (`Cardinal.eq`).
3. `#(Set ℕ) = 2^#ℕ = 2^ℵ₀ = 𝔠`. Lifting across universes keeps 𝔠 fixed, so `lift #(Set ℕ) = lift #(classes of T₁)`. This gives a bijection `Set ℕ ≃ classes of T₁` (`Cardinal.lift_mk_eq'`), and in particular an injection.

## Why the hypothesis is needed
Without Vaught's conjecture, ZFC (through Morley) allows a count of exactly ℵ₁. If 2^ℵ₀ > ℵ₁, a theory with ℵ₁ countable models could sit next to one with 2^ℵ₀ (such theories exist, for example the theory of infinitely many independent unary predicates). Then part 1 fails because the two counts differ, and part 2 fails because 𝔠 does not inject into a set of size ℵ₁. Ruling out an intermediate count is exactly the open content of the conjecture. No currently known argument shows that every theory with uncountably many countable models has the same count.

```lean
open FirstOrder FirstOrder.Language in
def Result : Prop :=
  ∀ (L₁ : FirstOrder.Language.{0, 0}) [Countable L₁.Symbols] (T₁ : L₁.Theory)
    (L₂ : FirstOrder.Language.{0, 0}) [Countable L₂.Symbols] (T₂ : L₂.Theory),
    T₁.IsComplete → T₂.IsComplete →
    ¬ Countable (CountableModelClasses T₁) → ¬ Countable (CountableModelClasses T₂) →
      Nonempty (CountableModelClasses T₁ ≃ CountableModelClasses T₂) ∧
      Nonempty (Set ℕ ↪ CountableModelClasses T₁)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim and `Result` say the same thing: there is a bijection between the isomorphism classes of countable models of T₁ and T₂, and `Set ℕ` injects into the classes of T₁. The quantifiers and hypotheses (complete theory, countable language, uncountably many classes) line up. The title says "the reals embed into each count", but Result gives the injection only for T₁. Since T₁ and T₂ are arbitrary, that is harmless. The "why needed" paragraph uses the theory of independent unary predicates as an example of a theory with 2^ℵ₀ countable models. That is correct, and it isn't part of the formal claim anyway.
- **FROM_WILD.** `Result` just restates Vaught's conjecture in its usual form: "if a theory has uncountably many countable models, it has 𝔠 many." The proof uses the hypothesis once, to rule out the "at most ℵ₀" branch, and then compares cardinals.
  - **Result implies the conjecture.** In ZFC, a countable complete theory has at most 𝔠 countable models up to isomorphism; that is elementary. Part 2 gives at least 𝔠 whenever the count is uncountable, so the count is exactly 𝔠, which is Vaught's conjecture. So `Result` is equivalent to the hypothesis, not a new consequence of it.
  - **Under CH it needs nothing.** If CH holds, Morley's theorem (the count is ≤ℵ₀, ℵ₁ or 2^ℵ₀) already gives `Result` in ZFC. All of its content sits in the ¬CH, exactly-ℵ₁ case, which is the conjecture itself.
  - Nothing new follows. The "bijection between any two such theories" is just the fact that two sets of size 𝔠 are in bijection.
- **NOVELTY.** The textbook statement is "uncountably many countable models ⇒ continuum many", with Morley's theorem reducing the question to the ℵ₁ case when CH fails. Wikipedia and MathWorld both give it in this form, and Steel's stronger "perfect set" version is shown to be equiprovable with it.
  - Search: "Vaught's conjecture equivalent formulation uncountably many countable models then continuum many Morley aleph_1".
  - Sources: [Wikipedia: Vaught conjecture](https://en.wikipedia.org/wiki/Vaught_conjecture), [MathWorld](https://mathworld.wolfram.com/VaughtsConjecture.html), [Montalbán, arXiv 1206.5682](https://arxiv.org/abs/1206.5682), [arXiv 1811.02472](https://arxiv.org/pdf/1811.02472).
- **Verdict:** not worth keeping. It is a relabelled form of the hypothesis.
