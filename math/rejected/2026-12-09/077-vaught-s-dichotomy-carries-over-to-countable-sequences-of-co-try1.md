# Vaught's dichotomy carries over to countable sequences of complete theories

- Hypothesis: #77 Vaught conjecture ([file](../../hypotheses/077-vaught-conjecture.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [077-vaught-s-dichotomy-carries-over-to-countable-sequences-of-co-try1.lean](077-vaught-s-dichotomy-carries-over-to-countable-sequences-of-co-try1.lean)

## Result
Take a sequence T₀, T₁, T₂, … of complete first-order theories, where each Tₙ is in its own countable language. Count the sequences (M₀, M₁, M₂, …) in which each Mₙ is a countable model of Tₙ, treating two sequences as the same when they agree coordinatewise up to isomorphism. That count is either at most ℵ₀ or exactly 2^ℵ₀.

The number of choices for the whole sequence is an infinite product of the individual counts. An infinite product of countable cardinals can jump from countable straight to the continuum. The result says it never lands strictly in between, however large the continuum is.

## How it follows from the hypothesis
1. Write Xₙ for the type of isomorphism classes of countable models of Tₙ. By the hypothesis, each #Xₙ is either ≤ ℵ₀ or = 𝔠. The objects being counted are exactly the elements of the dependent product ∏ₙ Xₙ.
2. If some Xₙ is empty, the product is empty and its cardinality is 0 ≤ ℵ₀. Otherwise, fix a base point x⁰ in the product.
3. Upper bound: every #Xₙ ≤ 𝔠, so each Xₙ embeds into (ℕ → Bool). Combining these embeddings gives an injection of the product into (ℕ × ℕ → Bool), which has size 𝔠. So the product has size at most 𝔠.
4. If some #Xₙ = 𝔠: the map a ↦ update x⁰ n a injects Xₙ into the product, so the product has size at least 𝔠. With step 3, it equals 𝔠.
5. If infinitely many Xₙ have at least two elements: call this index set S, and pick aₙ ≠ bₙ in Xₙ for each n in S. Coding a function f : S → Bool as "aₙ if f(n), else bₙ" (and x⁰ₙ off S) is an injection. Since S is countably infinite, this gives 2^ℵ₀ = 𝔠 as a lower bound, and step 3 gives equality.
6. Otherwise, every Xₙ is countable. This is where the hypothesis is used: it rules out sizes strictly between ℵ₀ and 𝔠. Also, only finitely many Xₙ have more than one element. Restricting to those finitely many coordinates is injective, because every other coordinate is a subsingleton. A finite product of countable types is countable, so the product is at most ℵ₀.

## Why the hypothesis is needed
Set T₀ = T for any complete theory T. For every n ≥ 1, let Tₙ be a complete theory with exactly one countable model, such as the theory of infinite sets in the empty language. The product then has exactly as many elements as T has countable models. So the Result, applied to that sequence, gives back Vaught's conjecture for T. The Result is therefore as strong as the open conjecture and cannot be proved without it. This reverse direction is an argument only; it is not proved in Lean below. Without the hypothesis, a single theory with ℵ₁ countable models, under ¬CH, would already be a counterexample.

```lean
open FirstOrder FirstOrder.Language in
def Result : Prop :=
  ∀ (L : ℕ → FirstOrder.Language.{0, 0}) [∀ n, Countable (L n).Symbols]
    (T : ∀ n, (L n).Theory),
    (∀ n, (T n).IsComplete) →
      Cardinal.mk (∀ n, CountableModelClasses (T n)) ≤ Cardinal.aleph0 ∨
      Cardinal.mk (∀ n, CountableModelClasses (T n)) = Cardinal.continuum
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** The English matches the Lean `Result`. It quantifies over a sequence of countable languages `L n` and complete theories `T n`, and asks whether the dependent product of the isomorphism-class types has cardinality ≤ ℵ₀ or = 𝔠. "Treating sequences as the same when they agree coordinatewise up to isomorphism" is exactly what the product of quotients means. The English claims nothing beyond this.
- **From the wild part: NO.** The Result is the hypothesis repackaged. The write-up itself shows the Result implies the hypothesis: pad a single theory T with theories that have exactly one countable model. In the other direction, the only real input is the hypothesis applied to each factor (#Xₙ ≤ ℵ₀ or = 𝔠). The rest is routine cardinal arithmetic:
  - An empty factor gives an empty product.
  - The product is at most 𝔠^ℵ₀ = 𝔠.
  - One factor of size 𝔠 forces the product to be 𝔠.
  - Infinitely many factors with at least two elements give 2^ℵ₀.
  - Otherwise you have a finite product of countable sets.
  
  The bound #Xₙ ≤ 𝔠 used in step 3 is already known without the hypothesis. So the statement is "Vaught's conjecture is closed under countable products": a mechanical closure property of the dichotomy "≤ ℵ₀ or = 𝔠", equivalent to the hypothesis. It brings no consequence beyond Vaught itself, and the conjecture is used only to sort each factor into one of two cases. This counts as a restatement or trivial extension, not a new consequence.
- **Novelty.** I ran one search ("Vaught conjecture countable product of theories number of countable models product dichotomy"). It found nothing stating this product form, only background: Morley's theorem that the count is ≤ ℵ₀, ℵ₁ or 2^ℵ₀, the Silver/Glimm–Effros dichotomy, and surveys. The product closure isn't written down anywhere I found, probably because it's an exercise-level observation and not because it's new. I wouldn't keep it.
- **Sources:** [Wikipedia: Vaught conjecture](https://en.wikipedia.org/wiki/Vaught_conjecture), [arXiv 2508.06854 (survey on the number of countable models)](https://arxiv.org/html/2508.06854v1), [arXiv 1304.0883](https://arxiv.org/pdf/1304.0883)
