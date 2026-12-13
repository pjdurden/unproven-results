# Uncountably many countable models are as many as countable sequences of them

- Hypothesis: #77 Vaught conjecture ([file](../../hypotheses/077-vaught-conjecture.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [077-uncountably-many-countable-models-are-as-many-as-countable-s-try1.lean](077-uncountably-many-countable-models-are-as-many-as-countable-s-try1.lean)

## Result
Take a complete first-order theory T in a countable language that has uncountably many countable models up to isomorphism. Then the set of isomorphism classes of its countable models has the same cardinality as the set of ℕ-indexed sequences of such classes. In symbols: if I(T) is uncountable, then I(T)^ℵ₀ = I(T).

## How it follows from the hypothesis
1. Apply the hypothesis to T. Either I(T) ≤ ℵ₀ or I(T) = 𝔠.
2. In the first case, I(T) ≤ ℵ₀ means the set of classes is countable (`Cardinal.mk_le_aleph0_iff`). This contradicts the assumption that it is uncountable.
3. In the second case, the cardinality of ℕ → X is #X ^ #ℕ, up to universe lifts (`Cardinal.mk_arrow`). Substituting #X = 𝔠 and #ℕ = ℵ₀ turns the left side into 𝔠^ℵ₀.
4. Since 𝔠^ℵ₀ = (2^ℵ₀)^ℵ₀ = 2^ℵ₀ = 𝔠 (`Cardinal.continuum_power_aleph0`), the left side is 𝔠. The right side is also 𝔠, so the two sides are equal.

## Why the hypothesis is needed
Without the hypothesis, ZFC only says that an uncountable I(T) is ℵ₁ or 𝔠 (Morley's theorem). If the continuum hypothesis fails, then ℵ₁^ℵ₀ ≥ 2^ℵ₀ > ℵ₁. So a theory with exactly ℵ₁ countable models would make the conclusion false. Ruling out such a theory is exactly what Vaught's conjecture does, and nothing in Mathlib can do it otherwise. The result says that the number of countable models of a complete theory, once it is uncountable, is fixed by taking countable powers.

```lean
open FirstOrder FirstOrder.Language in
/-- If a complete countable theory has uncountably many countable models up to
isomorphism, then there are exactly as many isomorphism classes as there are
countable sequences of isomorphism classes. -/
def Result : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory),
    T.IsComplete →
      ¬ Countable (CountableModelClasses T) →
        Cardinal.mk (ℕ → CountableModelClasses T) =
          Cardinal.mk (CountableModelClasses T)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement says the same thing as the Lean `Result`: for a complete theory T in a countable language with uncountably many countable models, #(ℕ → I(T)) = #I(T). The closing sentence ("fixed by taking countable powers") is only commentary and claims nothing extra.
- **From wild: no, because this is a lightly reworded restatement of the hypothesis.** By Morley's theorem (proved in ZFC, though not in Mathlib), an uncountable I(T) is either ℵ₁ or 𝔠.
  - Under CH: ℵ₁ = 𝔠 and 𝔠^ℵ₀ = 𝔠, so `Result` holds with no hypothesis at all.
  - Under ¬CH: ℵ₁^ℵ₀ ≥ 2^ℵ₀ > ℵ₁, so `Result` is exactly the statement that no theory has I(T) = ℵ₁. That is precisely Vaught's conjecture, and its open case is exactly this one.
  - So, given Morley, `Result` is just Vaught's conjecture again, rephrased as a cardinal-arithmetic identity.
- **How the hypothesis is used.** The proof uses it only to replace I(T) with 𝔠. After that it applies the standard fact 𝔠^ℵ₀ = 𝔠 (`Cardinal.continuum_power_aleph0`). There is no new mathematics. The "Why the hypothesis is needed" section concedes this itself: the conclusion fails exactly when there is a theory with ℵ₁ models under ¬CH.
- **Novelty: known.** Wikipedia already states that Morley's result reduces the conjecture to the case of ℵ₁ models with CH failing. A Marker lecture note shows that any counterexample has exactly ℵ₁ countable models. `Result` just puts that known reduction into different notation. The search found no work stating it as I(T)^ℵ₀ = I(T), but it adds nothing.
- **Formalisation.** I found no problems. `IsComplete` includes satisfiability, and counting models with carriers in Type 0 up to L-isomorphism is the standard I(T, ℵ₀). The formalisation is fine; the content is the problem.

**Verdict: not worth keeping.** It is a disguised restatement of the hypothesis followed by one standard cardinal-arithmetic step.

Sources:
- [Vaught conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Vaught_conjecture)
- [The number of countable models of first-order theories (arXiv 2508.06854)](https://arxiv.org/html/2508.06854v1)
- [Marker, infinitary logic notes](https://logic.amu.edu.pl/images/1/1f/Markerinfinitary5.pdf)
- [Laskowski, red herrings survey](https://www.math.umd.edu/~laskow/Pubs/redherringsaug2814.pdf)
