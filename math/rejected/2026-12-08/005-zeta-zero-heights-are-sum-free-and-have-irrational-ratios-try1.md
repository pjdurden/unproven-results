# Zeta zero heights are sum-free and have irrational ratios

- Hypothesis: #5 Linear independence of zeta zeros ([file](../../hypotheses/005-linear-independence-of-zeta-zeros.md), [Lean](../../formal/H005.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [005-zeta-zero-heights-are-sum-free-and-have-irrational-ratios-try1.lean](005-zeta-zero-heights-are-sum-free-and-have-irrational-ratios-try1.lean)

## Result
Take nontrivial zeros of the Riemann zeta function in the critical strip 0 < Re s < 1 with positive imaginary parts. Then:

1. **Ratios are irrational.** If Im ρ₁ = q · Im ρ₂ for some rational q, then Im ρ₁ = Im ρ₂. So two different zero heights never have a rational ratio. In particular, if γ is the height of a zero, then 2γ, 3γ and γ/2 are not heights of zeros.
2. **No height is a sum of two heights.** For any three such zeros ρ₁, ρ₂, ρ₃ (repeats allowed), Im ρ₁ + Im ρ₂ ≠ Im ρ₃.

## How it follows from the hypothesis
1. Write linear independence over ℚ in Finsupp form: every finitely supported ℚ-combination of ordinates that sums to 0 is the zero combination.
2. Each zero ρ in the strip with Im ρ > 0 gives an element of `zetaZeroOrdinates` whose value is Im ρ (lemma `mem_ord`).
3. Ratios. Let a and b be the ordinates of ρ₁ and ρ₂, and suppose Im ρ₁ = q · Im ρ₂ with Im ρ₁ ≠ Im ρ₂. Then a ≠ b. The combination 1·a − q·b sums to 0, so by step 1 it is the zero combination. Its coefficient at a is 1 − 0 = 1, which is a contradiction.
4. Sums. Suppose Im ρ₁ + Im ρ₂ = Im ρ₃, and let a, b, c be the three ordinates.
   - If c = a, then Im ρ₂ = 0, which contradicts positivity.
   - If c = b, then Im ρ₁ = 0, which is also a contradiction.
   - Otherwise, the combination a + b − c sums to 0, so it is the zero combination. Its coefficient at c is 0 + 0 − 1 = −1, which is a contradiction.

## Why the hypothesis is needed
Mathlib knows almost nothing about where the zeros of ζ lie. It cannot rule out that the height of one zero is exactly twice the height of another, or that one height is exactly the sum of two others. Excluding these coincidences is an exact arithmetic statement about the zeros, and it is open. The hypothesis is the only input here that forbids rational relations among the heights. Both parts are finite consequences of that independence: one uses a two-term relation and the other a three-term relation.

```lean
/-- Zeta zero heights: rational ratios are trivial, and no height is a sum of two heights. -/
def Result : Prop :=
  (∀ ρ₁ ρ₂ : ℂ, 0 < ρ₁.re → ρ₁.re < 1 → 0 < ρ₁.im → riemannZeta ρ₁ = 0 →
      0 < ρ₂.re → ρ₂.re < 1 → 0 < ρ₂.im → riemannZeta ρ₂ = 0 →
      ∀ q : ℚ, ρ₁.im = (q : ℝ) * ρ₂.im → ρ₁.im = ρ₂.im) ∧
  (∀ ρ₁ ρ₂ ρ₃ : ℂ, 0 < ρ₁.re → ρ₁.re < 1 → 0 < ρ₁.im → riemannZeta ρ₁ = 0 →
      0 < ρ₂.re → ρ₂.re < 1 → 0 < ρ₂.im → riemannZeta ρ₂ = 0 →
      0 < ρ₃.re → ρ₃.re < 1 → 0 < ρ₃.im → riemannZeta ρ₃ = 0 →
      ρ₁.im + ρ₂.im ≠ ρ₃.im)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English summary says what the Lean `Result` says and nothing more. Part 1 is the rational-ratio statement. The examples with 2γ, 3γ and γ/2 follow from it with q = 2, 3, 1/2. Part 2 is the sum-free statement and allows repeated zeros, which matches the Lean. Both use the same strip and positivity conditions as `zetaZeroOrdinates`.
- **FROM_WILD:** This is a special case of the hypothesis. Linear independence over ℚ rules out every nontrivial finite ℚ-relation among distinct ordinates. Result just picks out the two-term relation γ₁ − qγ₂ = 0 and the three-term relation γ₁ + γ₂ − γ₃ = 0. The only extra steps handle coincident indices, and positivity of the ordinates settles those. That is a direct use of the definition, which the rubric calls a restatement or special case, so the answer is NO. Both parts are open without the hypothesis, but they are clearly weaker than LI and not the part that makes LI interesting. They have none of LI's real consequences, such as Ingham's result on the Mertens function or the Rubinstein–Sarnak limiting distributions, which need the full independence through Kronecker–Weyl equidistribution.
- **NOVELTY:** Anyone who knows the conjecture would see these corollaries immediately. Papers on LI describe it as ruling out all such integer relations, and some report numerical checks that no small relations exist among the first ordinates. The search found no paper stating these two corollaries separately, but that is only because they are trivial instances.
- **Verdict:** Not worth keeping. The Lean statement is correct, but the result is a direct instance of the hypothesis.

Sources:
- [arXiv:1209.3843 (cited source)](https://arxiv.org/pdf/1209.3843)
- [An effective Linear Independence conjecture for the zeros of ζ (arXiv:2311.04860)](https://arxiv.org/pdf/2311.04860)
- [Kowalski, large sieve & independence of zeros (arXiv:0807.2118)](https://arxiv.org/pdf/0807.2118)
- [Martin, slides on LI / Grand Simplicity](https://personal.math.ubc.ca/~gerg/slides/Toronto-7Oct11.pdf)
- [Shifting the ordinates of zeros of ζ (arXiv:2405.11084)](https://arxiv.org/pdf/2405.11084)
