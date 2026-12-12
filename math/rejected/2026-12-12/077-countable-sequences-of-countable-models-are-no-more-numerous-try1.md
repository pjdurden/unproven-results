# Countable sequences of countable models are no more numerous than single models

- Hypothesis: #77 Vaught conjecture ([file](../../hypotheses/077-vaught-conjecture.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [077-countable-sequences-of-countable-models-are-no-more-numerous-try1.lean](077-countable-sequences-of-countable-models-are-no-more-numerous-try1.lean)

## Result
Take any complete first-order theory T in a countable language that has uncountably many countable models up to isomorphism. Then countable sequences of those isomorphism classes are exactly as numerous as the classes themselves. If N is the number of countable models of T, then N^ℵ₀ = N.

## How it follows from the hypothesis
1. Fix a countable language L, a complete theory T, and assume ℵ₀ < N, where N = #(CountableModelClasses T).
2. Apply the hypothesis to T. The case N ≤ ℵ₀ contradicts ℵ₀ < N, so N = 𝔠.
3. The cardinality of `ℕ → CountableModelClasses T` is (lift N)^(lift #ℕ) (`Cardinal.mk_arrow`). After substituting N = 𝔠 and #ℕ = ℵ₀ and removing the universe lifts, this is 𝔠^ℵ₀.
4. 𝔠^ℵ₀ = 𝔠 (`Cardinal.continuum_power_aleph0`), and 𝔠 = N by step 2.

## Why the hypothesis is needed
An uncountable N is always at least ℵ₁, and N^ℵ₀ ≥ 2^ℵ₀ = 𝔠 for every N ≥ 2. So N^ℵ₀ = N forces N ≥ 𝔠. Suppose the continuum hypothesis fails and some complete countable theory has exactly ℵ₁ countable models. Then N^ℵ₀ = ℵ₁^ℵ₀ = 𝔠 > ℵ₁ = N, and the Result fails. Ruling out that situation is exactly the open content of Vaught's conjecture. With the standard bound N ≤ 𝔠 (there are at most 𝔠 structures on ℕ), the Result in turn implies the hypothesis: uncountable N with N^ℵ₀ = N gives 𝔠 ≤ N ≤ 𝔠. So the Result is equivalent to Vaught's conjecture modulo that bound. Without the hypothesis it cannot be proved.

```lean
open FirstOrder FirstOrder.Language in
/-- If a complete theory in a countable language has uncountably many countable
models up to isomorphism, then countable sequences of such isomorphism classes
are exactly as numerous as the classes themselves. -/
def Result : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory),
    T.IsComplete →
      Cardinal.aleph0 < Cardinal.mk (CountableModelClasses T) →
      Cardinal.mk (ℕ → CountableModelClasses T) = Cardinal.mk (CountableModelClasses T)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Match.** The English "Result" section says what the Lean Result says: for a complete theory T in a countable language, ℵ₀ < N implies #(ℕ → classes) = N, i.e. N^ℵ₀ = N. The title, "Countable sequences of countable models are no more numerous than single models", is loose in two ways. It drops the condition that N is uncountable, and it says "models" where it means isomorphism classes. Finite N ≥ 2 would make the title false. The body states the claim precisely, so I count it as a match, but the title should be fixed.

**From wild.** This is a restatement of the hypothesis. Two facts are standard:
- N ≤ 𝔠 always, since there are only 𝔠 structures on ℕ.
- Uncountable N gives N^ℵ₀ ≥ 2^ℵ₀ = 𝔠.

So, given ℵ₀ < N, the statement "N^ℵ₀ = N" is equivalent to "N = 𝔠". That is the content of Vaught's conjecture, and the write-up's own last section says so. The proof just uses the hypothesis to get N = 𝔠 and then applies 𝔠^ℵ₀ = 𝔠, a textbook fact, so the hypothesis does all the work and nothing new is added. Morley's theorem already narrows uncountable N to ℵ₁ or 𝔠, so the Result is just another way of saying "no theory has exactly ℵ₁ < 𝔠 countable models." That is the usual form of the conjecture, which follows automatically under CH.

**Novelty.** I ran one search: "Vaught conjecture number of countable models aleph_1 Morley theorem continuum". The sources confirm the standard picture: the ℵ₁-or-𝔠 dichotomy, the conjecture following under CH, and Vaught's original 1961 question about exactly ℵ₁ models. The re-encoding as N^ℵ₀ = N is a trivial cardinal-arithmetic step and is in effect known; I found nothing that treats it as a separate result. Not keeping it.

Sources:
- [Wikipedia: Vaught conjecture](https://en.wikipedia.org/wiki/Vaught_conjecture)
- [Encyclopedia of Math: Vaught conjecture](https://encyclopediaofmath.org/wiki/Vaught_conjecture)
- [arXiv 2508.06854, The number of countable models of first-order theories](https://arxiv.org/html/2508.06854v1)
- [arXiv 1811.02472, Morley's theorem and Vaught's conjecture via algebraic logic](https://arxiv.org/pdf/1811.02472)
