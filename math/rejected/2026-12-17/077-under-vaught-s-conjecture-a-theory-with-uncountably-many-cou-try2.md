# Under Vaught's conjecture, a theory with uncountably many countable models can code any sequence of countable models of any countable theories

- Hypothesis: #77 Vaught conjecture ([file](../../hypotheses/077-vaught-conjecture.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [077-under-vaught-s-conjecture-a-theory-with-uncountably-many-cou-try2.lean](077-under-vaught-s-conjecture-a-theory-with-uncountably-many-cou-try2.lean)

## Result
Let T be a complete first-order theory in a countable language, and suppose T has uncountably many countable models up to isomorphism. Let T₀, T₁, T₂, ... be any sequence of first-order theories in countable languages. These theories need not be complete, and each one may use a different language. Then there is an injective map that sends each sequence (M₀, M₁, M₂, ...) to a countable model of T, where each Mᵢ is a countable model of Tᵢ and models on both sides are taken up to isomorphism. So the countable models of the single theory T can store every countable sequence of countable models of arbitrary countable theories, with different sequences going to different models.

## How it follows from the hypothesis
1. **Code a countable model by a set.** Take a countable model M and a surjection e : ℕ → M. The code of (M, e) is the set of indices in a fixed countable type `CodeIdx L` that record true facts about M:
   - a pair (a, b) with e a = e b;
   - a tuple (f, xs, k) with e k = f(e ∘ xs);
   - a tuple (R, xs) with R(e ∘ xs) true.
2. **Equal codes give isomorphic models (`iso_of_enc_eq`).** Suppose (M, e_M) and (N, e_N) have the same code. Let s be a section of e_M, and send m to e_N(s(m)). This map is well defined and bijective because the two equality patterns agree. It respects every function symbol and relation because the function graphs and relations agree. So it is an L-isomorphism.
3. **Isomorphism classes inject into Set ℕ (`classes_embed_setNat`).** This step does not use the hypothesis. Code a chosen representative of each class, then move the code into Set ℕ along an injection `CodeIdx L ↪ ℕ`.
4. **Sequences of sets pack into one set (`packSeq_injective`).** The map (Sᵢ) ↦ {m : unpair(m).2 ∈ S_{unpair(m).1}} is injective. Together with step 3, this injects ∏ᵢ (classes of Tᵢ) into Set ℕ.
5. **The only use of the hypothesis.** T is complete and has uncountably many classes, so Vaught's conjecture rules out the "at most ℵ₀" case. The number of classes is therefore 𝔠 = #(Set ℕ). This gives a bijection from `ULift (Set ℕ)` to the classes of T.
6. Composing step 4 with step 5 gives the injection.

## Why the hypothesis is needed
Steps 1 to 4 show that every countable theory has at most 𝔠 countable models. A countable product of such counts is therefore also at most 𝔠. Some of these products equal 𝔠. One example is when every Tᵢ is the theory of countably many independent unary predicates. So the Result forces every complete theory with uncountably many countable models to have at least 𝔠 of them.

Now suppose the continuum hypothesis fails and some complete theory has exactly ℵ₁ countable models. That count is smaller than 𝔠, so this theory could not receive such an injection. Ruling out exactly this case is the open part of Vaught's conjecture.

```lean
open FirstOrder FirstOrder.Language in
def Result : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory), T.IsComplete →
    ¬ Countable (CountableModelClasses T) →
    ∀ (Ls : ℕ → FirstOrder.Language.{0, 0}) [∀ i, Countable (Ls i).Symbols]
      (Ts : ∀ i, (Ls i).Theory),
      Nonempty ((∀ i, CountableModelClasses (Ts i)) ↪ CountableModelClasses T)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches the Lean statement. "Uncountably many countable models up to isomorphism" is `¬ Countable (CountableModelClasses T)`. The theories Tᵢ are arbitrary and need not be complete. The injection goes from the product of their isomorphism classes into the classes of T. One edge case: if some Tᵢ has no countable models, the product is empty and the claim holds trivially. The English does not say otherwise, so this is not a mismatch.
- **Not from the wild part: it is a restatement.** Steps 1–4 are standard facts that need no hypothesis. Each countable theory has at most 𝔠 countable models up to isomorphism, and 𝔠^ℵ₀ = 𝔠. So the Result says exactly "uncountably many classes ⇒ at least 𝔠 classes". With the known upper bound of 𝔠, that is "uncountable ⇒ exactly 𝔠", which is the usual statement of Vaught's conjecture. The direction also reverses: choose every Tᵢ to be the theory of countably many independent unary predicates, which has 𝔠 classes. Then the Result implies the conjecture. So the Result is equivalent to the hypothesis given standard facts, and the product-coding framing adds only routine set theory. The proof's own "Why the hypothesis is needed" section admits this: the Result only rules out a count of exactly ℵ₁, which is the open content of the conjecture itself.
- **Known.** "If n(T) > ℵ₀ then n(T) = 2^ℵ₀" is the standard formulation. By Morley's theorem (1970) the only other possibility is ℵ₁, so this restatement is folklore. I ran one web search; it turned up nothing new about this "coding" phrasing. It also surfaced a 2026 arXiv preprint claiming a counterexample to the conjecture for the infinitary logic L_{ω₁,ω}. I have not checked it. Even if it holds up, it does not settle the first-order version used here.
- **Verdict:** not worth keeping. It is a disguised equivalent form of the hypothesis.

Sources:
- [Vaught conjecture ,  Encyclopedia of Mathematics](https://encyclopediaofmath.org/wiki/Vaught_conjecture)
- [MathWorld: Vaught's Conjecture](https://mathworld.wolfram.com/VaughtsConjecture.html)
- [The number of countable models of first-order theories (arXiv 2508.06854)](https://arxiv.org/pdf/2508.06854)
- [A counterexample to Vaught's Conjecture for L_{ω₁,ω} (arXiv 2610.15217)](https://arxiv.org/pdf/2610.15217)
- [Wikipedia: Vaught conjecture](https://en.wikipedia.org/wiki/Vaught_conjecture)
