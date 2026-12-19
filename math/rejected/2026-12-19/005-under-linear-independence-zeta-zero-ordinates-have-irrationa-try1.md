# Under linear independence, zeta zero ordinates have irrational ratios and contain no sums or 3-term arithmetic progressions

- Hypothesis: #5 Linear independence of zeta zeros ([file](../../hypotheses/005-linear-independence-of-zeta-zeros.md), [Lean](../../formal/H005.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [005-under-linear-independence-zeta-zero-ordinates-have-irrationa-try1.lean](005-under-linear-independence-zeta-zero-ordinates-have-irrationa-try1.lean)

## Result
Let Z be the set of positive ordinates γ of nontrivial zeros of ζ (zeros with 0 < Re s < 1). Then three things hold:
1. **Irrational ratios.** For any two distinct γ, γ' in Z, the ratio γ/γ' is irrational. In other words, γ ≠ qγ' for every rational q.
2. **Sum-free.** Z is a sum-free set: there are no γ₁, γ₂, γ₃ in Z with γ₁ + γ₂ = γ₃. This includes the case γ₁ = γ₂, so no ordinate is twice another.
3. **No 3-term progressions.** Z contains no three-term arithmetic progression: there are no γ₁ ≠ γ₃ in Z and γ₂ in Z with γ₁ + γ₃ = 2γ₂.

## How it follows from the hypothesis
1. Linear independence is restated in finitely supported form: if a finitely supported rational weighting l on Z satisfies Σ l(γ)·γ = 0, then l = 0 (`lc_zero`).
2. **Ratios (`ratio`).** Suppose γ = qγ' with γ ≠ γ'. Take l = δ_γ − q·δ_γ'. Its combination is γ − qγ' = 0, so l = 0. But l evaluated at γ equals 1, because γ' ≠ γ. Contradiction.
3. **Sums (`sumfree`).** Suppose γ₁ + γ₂ = γ₃. Every ordinate is positive, so γ₃ differs from both γ₁ and γ₂. Take l = δ_γ₁ + δ_γ₂ − δ_γ₃. Its combination vanishes, so l = 0. But l evaluated at γ₃ equals −1. Contradiction.
4. **Progressions (`apfree`).** Suppose γ₁ + γ₃ = 2γ₂ with γ₁ ≠ γ₃. Then γ₂ ≠ γ₁, since otherwise γ₃ = γ₁. Take l = δ_γ₁ + δ_γ₃ − 2δ_γ₂. Its combination vanishes, so l = 0. But l evaluated at γ₁ equals 1. Contradiction.
5. `main` puts the three parts together.

## Why the hypothesis is needed
Nothing proven about ζ rules out an additive or multiplicative coincidence among zero ordinates. For example, no known result excludes one ordinate being exactly twice another, or two ordinates summing to a third. Each part of the Result is a statement about the exact positions of infinitely many transcendental-looking numbers, and all three are open unconditionally. The argument uses no analytic input about ζ beyond positivity of the ordinates. All of the arithmetic restriction comes from the independence hypothesis.

```lean
def Result : Prop :=
  (∀ a ∈ zetaZeroOrdinates, ∀ b ∈ zetaZeroOrdinates, a ≠ b → ∀ q : ℚ, a ≠ (q : ℝ) * b) ∧
  (∀ a ∈ zetaZeroOrdinates, ∀ b ∈ zetaZeroOrdinates, ∀ c ∈ zetaZeroOrdinates, a + b ≠ c) ∧
  (∀ a ∈ zetaZeroOrdinates, ∀ b ∈ zetaZeroOrdinates, ∀ c ∈ zetaZeroOrdinates,
      a ≠ c → a + c ≠ 2 * b)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says the same as Result and no more:
  - **Ratios:** distinct ordinates have irrational ratios, i.e. a ≠ q·b for every rational q.
  - **Sum-free:** no a + b = c, and the a = b case is included.
  - **No 3-term progressions:** no a + c = 2b with a ≠ c.
- **Not from the wild part.** Each part just applies the definition of linear independence to one fixed relation: γ − qγ′ = 0, γ₁ + γ₂ − γ₃ = 0, and γ₁ + γ₃ − 2γ₂ = 0, each with integer or rational coefficients. The proof itself says it uses nothing about ζ beyond the ordinates being positive. So Result is a direct special case of the hypothesis, and LI is used only in a trivial, instantiated way. The independence of the zeros does no real mathematical work. It is also far weaker than the consequence the hypothesis is known for (Ingham's result that M(x)/√x is unbounded).
- **Known.** These are textbook consequences of LI that anyone states when first explaining the conjecture. Related unconditional and computational work exists:
  - Ingham's linear relations with coefficients bounded by 2.
  - Checks that the first 20 zeros, and later the first 500, have no nontrivial relation with small coefficients. This covers sum and progression relations with coefficients ±1, ±2 at low height.
- **Sources:**
  - [Linear relations of zeroes of the zeta-function (arXiv 1209.3843)](https://ar5iv.labs.arxiv.org/html/1209.3843)
  - [An effective LI conjecture (arXiv 2311.04860)](https://arxiv.org/pdf/2311.04860)
  - [AMS abstract](https://www.ams.org/amsmtgs/2165_abstracts/1050-11-7.pdf)
  - [Kowalski, independence of zeros (arXiv 0807.2118)](https://arxiv.org/pdf/0807.2118)
- **Verdict:** not worth keeping.
