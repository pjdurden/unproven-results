# The positive zeta zero ordinates form a Sidon set

- Hypothesis: #5 Linear independence of zeta zeros ([file](../../hypotheses/005-linear-independence-of-zeta-zeros.md), [Lean](../../formal/H005.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [005-the-positive-zeta-zero-ordinates-form-a-sidon-set-try1.lean](005-the-positive-zeta-zero-ordinates-form-a-sidon-set-try1.lean)

## Result
Take any positive ordinates γ₁, γ₂, γ₃, γ₄ of nontrivial zeros of the Riemann zeta function. If γ₁ + γ₂ = γ₃ + γ₄, then the pair {γ₁, γ₂} is the same as the pair {γ₃, γ₄}. So the ordinates form a Sidon set: each sum of two ordinates comes from only one pair. One consequence is that no three distinct ordinates are in arithmetic progression. Put γ₁ + γ₃ = γ₂ + γ₂; the Sidon property then forces γ₁ = γ₂ = γ₃.

## How it follows from the hypothesis
1. The hypothesis says the family γ ↦ γ, indexed by the set of ordinates, is linearly independent over ℚ. By `linearIndependent_iff`, the only finitely supported ℚ-combination with value 0 is the zero combination.
2. Suppose a + b = c + d. Form the finitely supported function f = δ_a + δ_b − δ_c − δ_d with rational coefficients. Its linear combination is a + b − c − d, which is 0. Step 1 then gives f = 0.
3. If c = a, then a + b = a + d, so b = d. If d = a, then b = c. Either way the two pairs agree.
4. Otherwise c ≠ a and d ≠ a. Evaluate f at a: δ_a(a) = 1, δ_b(a) ≥ 0, δ_c(a) = 0 and δ_d(a) = 0. So f(a) ≥ 1, which contradicts f = 0.
5. Lifting this from subtype elements to real numbers gives the statement about real ordinates.

## Why the hypothesis is needed
Mathlib cannot locate even one nontrivial zero of zeta, and nothing it proves rules out additive coincidences among their heights. Whether the zero ordinates form a Sidon set is an open question. A relation such as γ₁ + γ₂ = γ₃ + γ₄ with different pairs is consistent with everything proven about zeta. Only the full ℚ-linear independence rules out every such 4-term relation. Without the hypothesis, no information about the arithmetic of the ordinates is available.

```lean
/-- Sidon property of the positive zeta zero ordinates: every sum of two ordinates
determines the pair (as an unordered pair). -/
def Result : Prop :=
  ∀ a b c d : ℝ, a ∈ zetaZeroOrdinates → b ∈ zetaZeroOrdinates →
    c ∈ zetaZeroOrdinates → d ∈ zetaZeroOrdinates →
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**Match.** The English says the same thing as `Result`. If two pairs of positive ordinates have the same sum, they are the same pair, with order ignored. The remark about arithmetic progressions follows directly from `Result` (take a + c = b + b), so it adds nothing new. The Lean set uses zeros with 0 < Re s < 1 and keeps each γ > 0 once, which matches the intended meaning.

**From the wild part: no.** `Result` is a trivial special case of the hypothesis, not a real consequence of it.
- A relation γ₁ + γ₂ − γ₃ − γ₄ = 0 is a ℚ-linear relation with coefficients ±1 on at most four ordinates. Linear independence (LI) forbids every nontrivial relation of that kind. So `Result` is LI applied to one small family of relations, with only a few lines of bookkeeping about which elements are equal.
- The proof uses nothing about zeta, nothing analytic and no other part of LI. The same argument works for any ℚ-linearly independent set of reals: such a set is always a Sidon set. This is a standard fact.
- The "why the hypothesis is needed" section only shows that the statement is unconditionally open. It does not show that the hypothesis does real work. The main thing in the hypothesis, the Ingham/Mertens consequence that makes LI interesting, is not touched.
- This is the "restatement or special case" situation, so the answer is NO.

**Novelty.** I searched for LI together with "γ₁+γ₂=γ₃+γ₄" and "Sidon" and found no source that states the Sidon framing. That is only because it is too obvious to write down. The closest source, Best's paper (arXiv 1209.3843), checks numerically that small zeros have no relations with bounded coefficients. That check already covers this ±1 case for those zeros. No other result I found mentions Sidon sets or additive energy for zeta zeros.

**Verdict:** not worth keeping. It is correct, but it is a one-line corollary of LI with nothing new in it.

Sources:
- [Linear relations of zeroes of the zeta-function (Best et al., arXiv 1209.3843)](https://arxiv.org/pdf/1209.3843)
- [ar5iv version](https://ar5iv.labs.arxiv.org/html/1209.3843)
- [An effective Linear Independence conjecture for the zeros of the Riemann zeta function (arXiv 2311.04860)](https://arxiv.org/pdf/2311.04860)
- [Relations among some conjectures on the Möbius function and the Riemann zeta-function (arXiv 1705.00853)](https://arxiv.org/pdf/1705.00853)
