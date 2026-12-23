# Countably many complete theories together never have a number of countable models strictly between ℵ₀ and 𝔠

- Hypothesis: #77 Vaught conjecture ([file](../../hypotheses/077-vaught-conjecture.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [077-countably-many-complete-theories-together-never-have-a-numbe-try1.lean](077-countably-many-complete-theories-together-never-have-a-numbe-try1.lean)

## Result
Take any sequence (L_n, T_n), n ∈ ℕ, where each L_n is a countable first-order language and each T_n is a complete L_n-theory. Count all countable models of all the T_n together, up to isomorphism (models of different theories are counted separately). The total is either at most ℵ₀ or exactly 2^ℵ₀. So putting countably many complete theories side by side still never gives a model count strictly between ℵ₀ and the continuum, including ℵ₁ when CH fails.

## How it follows from the hypothesis
1. Apply the hypothesis to each T_n separately. For every n, the number κ_n of isomorphism classes of countable models of T_n is at most ℵ₀ or exactly 𝔠.
2. Case 1: every κ_n is at most ℵ₀. Then each class type is countable. A sigma type over ℕ whose fibres are all countable is countable, so the total is at most ℵ₀.
3. Case 2: some κ_n is above ℵ₀. By step 1 it equals 𝔠.
4. Lower bound: the map x ↦ ⟨n, x⟩ embeds the classes of T_n into the total. So 𝔠 ≤ total.
5. Upper bound: by step 1, every κ_m is at most 𝔠. Pick an embedding e_m of the classes of T_m into one fixed type of size 𝔠. Then ⟨m, x⟩ ↦ (m, e_m x) is injective into ℕ × (a type of size 𝔠). So the total is at most ℵ₀ · 𝔠 ≤ max(ℵ₀, 𝔠) = 𝔠.
6. Antisymmetry of ≤ gives total = 𝔠.

## Why the hypothesis is needed
Without it, each κ_n is only known to be some cardinal at most 𝔠, and any value is possible. The total can be anything that the individual counts allow. The statement also implies the hypothesis back. Take the constant sequence T_n = T. The total is then ℵ₀ · κ, which equals κ when κ is infinite. So a forbidden count like κ = ℵ₁ < 𝔠 for one theory would give a forbidden total. This means the Result is exactly as strong as Vaught's conjecture, and it cannot be proved from Mathlib alone unless the conjecture itself can.

```lean
open FirstOrder FirstOrder.Language in
/-- For any sequence of complete theories in countable languages, the total number of
isomorphism classes of countable models (summed over the sequence) is either at most
countable or exactly the continuum. -/
def Result : Prop :=
  ∀ (L : ℕ → FirstOrder.Language.{0, 0}) [∀ n, Countable (L n).Symbols]
    (T : ∀ n, (L n).Theory), (∀ n, (T n).IsComplete) →
      Cardinal.mk (Σ n, CountableModelClasses (T n)) ≤ Cardinal.aleph0 ∨
      Cardinal.mk (Σ n, CountableModelClasses (T n)) = Cardinal.continuum
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES: **MATCH.** The English statement says the same thing as the Lean Result. You take a sequence (L_n, T_n) of countable languages with complete theories and count the isomorphism classes of countable models across the whole sequence, as the Σ-type over n. That total is either ≤ ℵ₀ or exactly 𝔠. The Lean definition lets "countable" include finite models and requires carriers to be in `Type 0`; neither changes the meaning. The English adds nothing beyond this.

**FROM_WILD: NO.** The Result is just Vaught's conjecture restated, which the write-up admits ("exactly as strong as Vaught's conjecture"). The proof applies the hypothesis to each T_n one at a time. Everything after that is routine cardinal arithmetic:
- a countable sum of countable sets is countable;
- ℵ₀·𝔠 = 𝔠;
- the bound goes both ways, so the two totals are equal.

Applying the constant sequence T_n = T gets the hypothesis back, so you learn nothing new. Wrapping the original statement in a countable disjoint union is a decorative relabelling, not a consequence that depends on the hard part. Not worth keeping.

**NOVELTY.** I ran one search (Vaught conjecture, countably many complete theories, countable union). It found only standard material on the conjecture: Morley's theorem that the count is ≤ ℵ₁ or 2^ℵ₀, and Shelah's ω-stable case. Nothing states this countable-sum version, but it is a folklore-level triviality, so "not found" says nothing about its value.

Sources:
- [Vaught conjecture, Wikipedia](https://en.wikipedia.org/wiki/Vaught_conjecture)
- [Pillay–Tanović, The number of countable models of first-order theories (arXiv 2508.06854)](https://arxiv.org/html/2508.06854v1)
- [MathWorld: Vaught's Conjecture](https://mathworld.wolfram.com/VaughtsConjecture.html)
- [Distinguishing Models by Formulas and the Number of Countable Models (arXiv 1301.0994)](https://arxiv.org/pdf/1301.0994)
