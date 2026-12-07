# Uncountably many countable models can encode countable sequences of themselves

- Hypothesis: #77 Vaught conjecture ([file](../../hypotheses/077-vaught-conjecture.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [077-uncountably-many-countable-models-can-encode-countable-seque-try1.lean](077-uncountably-many-countable-models-can-encode-countable-seque-try1.lean)

## Result
Take any complete first-order theory T in a countable language that has uncountably many countable models up to isomorphism. Then the isomorphism classes of its countable models are in bijection with the countable sequences of such classes. In other words, a single isomorphism class can code an ℕ-indexed sequence of isomorphism classes, and the coding loses nothing.

## How it follows from the hypothesis
1. Fix a countable language L and a complete theory T. Assume the type of isomorphism classes of countable models of T is not countable.
2. Apply the hypothesis to T. It gives two cases: the number of classes κ satisfies κ ≤ ℵ₀, or κ = 𝔠.
3. The first case is impossible. In Mathlib, `#X ≤ ℵ₀` is equivalent to `Countable X` (`Cardinal.mk_le_aleph0_iff`), and we assumed the classes are uncountable. So κ = 𝔠.
4. The number of functions ℕ → X is `lift #X ^ lift #ℕ` (`Cardinal.mk_arrow`), which here is 𝔠 ^ ℵ₀.
5. 𝔠 ^ ℵ₀ = 𝔠 (`Cardinal.continuum_power_aleph0`). So X and ℕ → X have the same cardinality.
6. Two types with the same cardinality are in bijection (`Cardinal.eq`).

## Why the hypothesis is needed
Without the hypothesis, the number of countable models could be any uncountable κ ≤ 𝔠. One example is κ = ℵ₁ while 𝔠 > ℵ₁. Then κ^ℵ₀ ≥ 2^ℵ₀ = 𝔠 > κ, so no such bijection could exist. The only way to rule out these intermediate counts is the dichotomy that Vaught's conjecture asserts. So proving Result directly would require deciding exactly the case Vaught's conjecture is about.

```lean
open FirstOrder FirstOrder.Language in
def Result : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory),
    T.IsComplete →
      ¬ Countable (CountableModelClasses T) →
      Nonempty (CountableModelClasses T ≃ (ℕ → CountableModelClasses T))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says what `Result` says and nothing more: for a complete theory in a countable language with uncountably many isomorphism classes of countable models, the type of classes X is in bijection with ℕ → X. The Lean "countable models" are models whose carrier is in `Type 0` and is `Countable`, quotiented by isomorphism. That is the standard notion, and the English does not overclaim.
- **From the wild part: no, because Result is just the hypothesis restated.** Only basic facts are needed to go back and forth. Write κ for the number of classes.
  - Every complete theory in a countable language has at most 𝔠 countable models up to isomorphism, since each one can be coded by a subset of ℕ. So uncountable κ means ℵ₁ ≤ κ ≤ 𝔠.
  - If κ = 𝔠, then κ^ℵ₀ = κ. This is the Hypothesis → Result direction.
  - If κ^ℵ₀ = κ, then κ ≥ 2^ℵ₀ = 𝔠. Combined with κ ≤ 𝔠, this gives κ = 𝔠. That is exactly the Vaught dichotomy, so Result → Hypothesis also holds. It doesn't even need Morley's theorem.
  - So Result ⇔ Vaught's conjecture, and the gap is closed by the one-line identity 𝔠^ℵ₀ = 𝔠. The submission's own "Why the hypothesis is needed" section admits this when it says proving Result directly "would require deciding exactly the case Vaught's conjecture is about." The hypothesis is used in full but decoratively: its conclusion is relabelled as "X ≃ ℕ → X." Nothing new is learned beyond the conjecture itself.
- **Novelty.** The only open case is the one Morley's theorem leaves: exactly ℵ₁ countable models without CH (the count is either at most ℵ₁ or exactly 𝔠). It is standard and immediate that Vaught's conjecture is equivalent to "κ uncountable ⇒ κ = 𝔠 (equivalently κ^ℵ₀ = κ)." The "self-encoding" phrasing is a cosmetic rewording of a known equivalence. I ran one search and found no separate published statement of the bijection form, but it is a trivial reformulation, so it adds nothing.
- **Verdict:** don't keep it. It is a tautological restatement of the hypothesis, and the "wild" content enters only through the identity 𝔠^ℵ₀ = 𝔠.

Sources:
- [Vaught conjecture – Encyclopedia of Mathematics](https://encyclopediaofmath.org/wiki/Vaught_conjecture)
- [Vaught conjecture – Wikipedia](https://en.wikipedia.org/wiki/Vaught_conjecture)
- [The number of countable models of first-order theories (arXiv 2508.06854)](https://arxiv.org/html/2508.06854v1)
- [Morley's theorem and Vaught's conjecture via Algebraic logic (arXiv 1811.02472)](https://arxiv.org/pdf/1811.02472)
