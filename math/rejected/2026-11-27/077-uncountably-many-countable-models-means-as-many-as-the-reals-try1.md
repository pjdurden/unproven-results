# Uncountably many countable models means as many as the reals, and closed under countable sequences

- Hypothesis: #77 Vaught conjecture ([file](../../hypotheses/077-vaught-conjecture.md), [Lean](../../formal/H077.lean))
- Date: 2026-11-27
- Status: REJECTED
- Lean: [077-uncountably-many-countable-models-means-as-many-as-the-reals-try1.lean](077-uncountably-many-countable-models-means-as-many-as-the-reals-try1.lean)

## Result
Let T be a complete first-order theory in a countable language, and suppose T has uncountably many countable models up to isomorphism. Then two things hold:
1. The isomorphism classes of countable models of T are in bijection with ℝ.
2. Countable sequences of such classes are in bijection with the classes themselves: (ℕ → Classes(T)) ≃ Classes(T).

Part 2 says the number N of countable models satisfies N^ℵ₀ = N. ZFC only shows ℵ₁ ≤ N ≤ 𝔠, and this bound does not give N^ℵ₀ = N: if N were ℵ₁ < 𝔠, then N^ℵ₀ would be 𝔠, which is larger than N.

## How it follows from the hypothesis
1. Assume T is uncountable in the sense above. Then #Classes(T) ≤ ℵ₀ fails, because `mk_le_aleph0_iff` would make the classes countable.
2. The hypothesis says #Classes(T) ≤ ℵ₀ or #Classes(T) = 𝔠. Step 1 rules out the first case, so #Classes(T) = 𝔠.
3. #ℝ = 𝔠. Lifting across universes (Classes(T) lives in `Type 1`, ℝ in `Type 0`) gives a bijection Classes(T) ≃ ℝ.
4. Cardinal arithmetic gives 𝔠^ℵ₀ = 𝔠, so #(ℕ → ℝ) = #ℝ and (ℕ → ℝ) ≃ ℝ.
5. Compose (ℕ → Classes(T)) ≃ (ℕ → ℝ) ≃ ℝ ≃ Classes(T).
6. The converse also holds. If the classes are not countably many, the Result gives a bijection with ℝ, so their cardinality is 𝔠. This is the hypothesis back again.

## Why the hypothesis is needed
Without the hypothesis, ZFC only places N between ℵ₁ and 𝔠. When the continuum hypothesis fails, nothing rules out N = ℵ₁. In that case Classes(T) is not in bijection with ℝ, and N^ℵ₀ = 𝔠 is not equal to N, so both parts of the Result fail. Ruling out every uncountable value except 𝔠 is exactly the content of Vaught's conjecture, and the `reverse` theorem shows the Result is equivalent to it.

```lean
open FirstOrder FirstOrder.Language in
def Result : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory),
    T.IsComplete → Uncountable (CountableModelClasses T) →
      Nonempty (CountableModelClasses T ≃ ℝ) ∧
      Nonempty ((ℕ → CountableModelClasses T) ≃ CountableModelClasses T)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English accurately describes the Lean Result. Part 1 says the isomorphism classes are in bijection with ℝ, and part 2 says (ℕ → Classes) ≃ Classes. The ZFC remark slightly understates what is known: Morley's theorem already puts N in {ℵ₁, 𝔠} for uncountable N, not just ℵ₁ ≤ N ≤ 𝔠. That doesn't change what the Result claims.

The Result fails FROM_WILD because it is just Vaught's conjecture restated, and the submission says so itself with its "reverse" theorem.
- **Part 1** says "uncountable implies #Classes = 𝔠", which is the hypothesis's second case with the first ruled out. The Lean step only changes ≤ℵ₀ into `Countable` and lifts a cardinal equality across universes into a bijection.
- **Part 2** is the standard fact 𝔠^ℵ₀ = 𝔠 carried over along part 1's bijection. It adds no mathematical content.

The hypothesis is used in full, but only to say the same thing again. The "Why the hypothesis is needed" section repeats that the Result *is* the conjecture. Its only new piece is the ℵ₁^ℵ₀ = 𝔠 observation about part 2, which is textbook cardinal arithmetic.

Novelty: Vaught's conjecture and Morley's trichotomy (ℵ₀, ℵ₁ or 𝔠) are classical results, so this is known. Search run: "Vaught conjecture Morley theorem number of countable models ℵ1 or continuum".

Verdict: not worth keeping. It is a reformulation of the hypothesis with a decorative corollary attached.

Sources:
- [Vaught conjecture – Wikipedia](https://en.wikipedia.org/wiki/Vaught_conjecture)
- [Spectrum of a theory – Wikipedia](https://en.wikipedia.org/wiki/Spectrum_of_a_theory)
- [The number of countable models of first-order theories (arXiv 2508.06854)](https://arxiv.org/html/2508.06854v1)
- [Morley, JSL article](https://www.doi.org/10.2307/2273984)
