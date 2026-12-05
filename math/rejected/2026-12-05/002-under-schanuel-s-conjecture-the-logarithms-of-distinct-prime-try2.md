# Under Schanuel's conjecture, the logarithms of distinct primes are algebraically independent

- Hypothesis: #2 Schanuel's conjecture ([file](../../hypotheses/002-schanuel-s-conjecture.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [002-under-schanuel-s-conjecture-the-logarithms-of-distinct-prime-try2.lean](002-under-schanuel-s-conjecture-the-logarithms-of-distinct-prime-try2.lean)

## Result
Take any finite list of distinct primes p₁, …, pₙ. Then the field ℚ(log p₁, …, log pₙ) contains n complex numbers that are algebraically independent over ℚ. The field has only n generators, so its transcendence degree is exactly n. This is the same as saying that log p₁, …, log pₙ are algebraically independent over ℚ. So no nonzero polynomial with rational coefficients vanishes at (log 2, log 3, log 5, …). For example, log 2 · log 3, (log 2)² + log 5 and log 3 / log 2 + log 7 are all irrational. Nothing like this is known without the conjecture. Even whether log 2 and log 3 are algebraically independent is open.

## How it follows from the hypothesis
1. **Only the trivial integer relation (unique factorization).** Suppose c ∈ ℤⁿ and Σ cᵢ log pᵢ = 0. Write cᵢ = aᵢ − bᵢ with aᵢ = max(cᵢ, 0) and bᵢ = max(−cᵢ, 0). Then log ∏ pᵢ^{aᵢ} = log ∏ pᵢ^{bᵢ}. Since log is injective on the positive reals, ∏ pᵢ^{aᵢ} = ∏ pᵢ^{bᵢ} as natural numbers. Because the primes are distinct, the exponent of p_j in this number is a_j on the left and b_j on the right. So a_j = b_j, and therefore c_j = 0 (`int_rel_trivial`).
2. **Only the trivial rational relation.** Suppose Σ gᵢ log pᵢ = 0 in ℂ with gᵢ ∈ ℚ. This is a real relation. Multiply it by D = ∏ den(gᵢ). Each gᵢ·D is an integer, so step 1 makes it zero. Since D ≠ 0, gᵢ = 0. So the numbers zᵢ = log pᵢ are ℚ-linearly independent in ℂ (`log_primes_linIndep`).
3. **Apply Schanuel.** The hypothesis gives n algebraically independent elements of ℚ(z₁, …, zₙ, e^{z₁}, …, e^{zₙ}).
4. **The exponentials add nothing.** Each e^{zᵢ} = pᵢ is rational. So ℚ(z, e^z) ⊆ ℚ(z) (`adjoin_le_iff`), and the n independent elements already lie in ℚ(log p₁, …, log pₙ).

## Why the hypothesis is needed
Without the conjecture, the strongest known results are Baker's theorem and Gelfond–Schneider. Baker's theorem says that if logarithms of algebraic numbers are linearly independent over ℚ, they are also linearly independent over the algebraic numbers. Gelfond–Schneider gives, for example, that log 3/log 2 is transcendental. Neither says anything about polynomial relations of degree 2 or higher. It is open whether log 2 and log 3 are algebraically independent, and even whether log 2 · log 3 is irrational. Steps 1, 2 and 4 are elementary. All of the transcendence content comes from Schanuel's lower bound on transcendence degree in step 3.

```lean
/-- For every finite family of distinct primes `p₁, …, pₙ`, the field
`ℚ(log p₁, …, log pₙ)` has transcendence degree `n`: it contains `n` complex numbers
that are algebraically independent over `ℚ`. -/
def Result : Prop :=
  ∀ (n : ℕ) (p : Fin n → ℕ), (∀ i, (p i).Prime) → Function.Injective p →
    ∃ f : Fin n → ℂ,
      (∀ i, f i ∈ IntermediateField.adjoin ℚ
        (Set.range fun i => ((Real.log (p i) : ℝ) : ℂ))) ∧
      AlgebraicIndependent ℚ f
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** Result says that ℚ(log p₁,…,log pₙ) contains n complex numbers that are algebraically independent over ℚ. The field has n generators, so this is equivalent to log p₁,…,log pₙ themselves being algebraically independent, which is what the English says. The English adds examples (log 2·log 3, (log 2)²+log 5 and log 3/log 2+log 7 are irrational). These follow directly, since a rational value c would give the nonzero polynomial relation P − c = 0. Its remarks about what is open without the conjecture are correct. It does not claim more than Result.
- **FROM_WILD: the proof just plugs specific numbers into Schanuel.** It sets zᵢ = log pᵢ. ℚ-linear independence of these follows from unique factorization, which is elementary. Each e^{zᵢ} = pᵢ lies in ℚ, so the exponentials add nothing to the field. All of the transcendence content is Schanuel's conclusion applied directly to these numbers, with no further idea. This is a special case of the textbook "logarithms of algebraic numbers" case of Schanuel, which says that ℚ-linearly independent logarithms of algebraic numbers are algebraically independent. Logarithms of distinct primes are the simplest example of that. The result does depend on Schanuel being true, but the rubric says to answer NO when the hypothesis is only instantiated or the result is a special case.
- **NOVELTY: KNOWN.**
  - Wikipedia's Schanuel's conjecture page says that choosing the zᵢ with all e^{zᵢ} algebraic "would prove that linearly independent logarithms of algebraic numbers are algebraically independent."
  - Waldschmidt (Colloquium De Giorgi 2014) calls this "arguably the most important special case of Schanuel's conjecture."
  - The arXiv paper "Some consequences of Schanuel's Conjecture" (0804.3550) lists consequences of this kind, including the transcendence of (log 2)(log 3).
- **Verdict:** Not worth keeping. It is a standard textbook corollary, and the Lean statement only formalizes a well-known special case.
- **Sources:**
  - [Wikipedia: Schanuel's conjecture](https://www.wikipedia.org/wiki/Schanuel%27s_conjecture)
  - [Waldschmidt, Schanuel's conjecture colloquium (PDF)](https://webusers.imj-prg.fr/%7Emichel.waldschmidt/articles/pdf/ColloquiumDeGiorgiSchanuelConjecture2014.pdf)
  - [Some consequences of Schanuel's Conjecture (arXiv 0804.3550)](https://arxiv.org/pdf/0804.3550)
  - [Open Diophantine Problems (arXiv math/0312440)](https://arxiv.org/pdf/math/0312440)
