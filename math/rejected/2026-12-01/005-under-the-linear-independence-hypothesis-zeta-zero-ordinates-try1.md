# Under the linear independence hypothesis, zeta zero ordinates form a sum-free Sidon set with irrational ratios

- Hypothesis: #5 Linear independence of zeta zeros ([file](../../hypotheses/005-linear-independence-of-zeta-zeros.md), [Lean](../../formal/H005.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [005-under-the-linear-independence-hypothesis-zeta-zero-ordinates-try1.lean](005-under-the-linear-independence-hypothesis-zeta-zero-ordinates-try1.lean)

## Result
Let Γ be the set of positive ordinates of nontrivial zeros of ζ (zeros with 0 < Re s < 1). Then all three of the following hold:

1. **Sidon set.** If a, b, c, d ∈ Γ and a + b = c + d, then {a, b} = {c, d}. So all pairwise sums of ordinates are distinct, and no three ordinates form an arithmetic progression.
2. **Sum-free.** No ordinate is the sum of two ordinates, whether the two are equal or distinct. In particular, twice an ordinate is never an ordinate.
3. **Irrational ratios.** For distinct a, b ∈ Γ, the ratio a/b is irrational.

## How it follows from the hypothesis
1. **Turning independence into a usable rule.** Rewrite linear independence as: if a finitely supported ℚ-combination f of the elements of Γ sums to 0, then f = 0 (lemma `coeff_zero`).
2. **Sidon property.** Suppose a + b = c + d.
   - If a = c, then b = d follows by subtraction. If a = d, then b = c.
   - Otherwise a is different from both c and d. Take f = δ_a + δ_b − δ_c − δ_d. It sums to a + b − c − d = 0, so f = 0 by step 1.
   - Now evaluate f at a. The value is 1 + [b = a], which is 1 or 2. It cannot be 0, so this case is impossible (lemma `sidon`).
3. **Sum-free.** Suppose a + b = c. Ordinates are positive, so c ≠ a and c ≠ b.
   - Take f = δ_a + δ_b − δ_c. It sums to 0, so f = 0 by step 1.
   - Evaluating f at c gives −1, a contradiction (lemma `sumfree`).
4. **Irrational ratios.** Suppose a/b = q with q rational and a ≠ b. Since b > 0, a = q·b.
   - Take f = δ_a − q·δ_b. It sums to a − q·b = 0, so f = 0 by step 1.
   - Evaluating f at a gives 1, a contradiction (lemma `irr`).
5. **Conclusion.** Restate each part for real numbers belonging to Γ (theorem `main`).

## Why the hypothesis is needed
Mathlib does not prove that any nontrivial zero exists. Nothing is known that rules out additive relations among the ordinates, such as γ₁ + γ₂ = γ₃ + γ₄, γ₃ = γ₁ + γ₂, or γ₁/γ₂ ∈ ℚ. Whether the ordinates form a Sidon set, a sum-free set, or have pairwise irrational ratios is open; each of these is a nontrivial "no coincidence" statement about the zeros. The independence hypothesis is exactly what rules out these relations. Each one is ruled out by a separate cancellation argument on a specific small combination, using positivity of the ordinates and case analysis on which ordinates coincide.

```lean
def Result : Prop :=
  (∀ a b c d : ℝ, a ∈ zetaZeroOrdinates → b ∈ zetaZeroOrdinates → c ∈ zetaZeroOrdinates →
      d ∈ zetaZeroOrdinates → a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧
  (∀ a b c : ℝ, a ∈ zetaZeroOrdinates → b ∈ zetaZeroOrdinates → c ∈ zetaZeroOrdinates →
      a + b ≠ c) ∧
  (∀ a b : ℝ, a ∈ zetaZeroOrdinates → b ∈ zetaZeroOrdinates → a ≠ b → Irrational (a / b))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Not worth keeping.

**1. Match.** The English matches Result. Result has three parts: the Sidon property, sum-freeness (including a = b), and irrational ratios for distinct a, b. The extra remarks in the English also follow from Result: "no 3-term arithmetic progression" comes from the Sidon part with a+c = b+b, and "2γ is never an ordinate" comes from the sum-free part with a = b. Nothing is overstated.

**2. Not from the wild part.** Each part of Result just applies ℚ-linear independence to one specific short combination of ordinates:
- δ_a + δ_b − δ_c − δ_d for the Sidon part
- δ_a + δ_b − δ_c for the sum-free part
- δ_a − q·δ_b for the ratio part

These are direct special cases of the hypothesis. "No nontrivial ℚ-relation" is the definition of linear independence, and these are three small ℚ-relations. Positivity of the ordinates is the only extra input, and it is built into the definition of the set. None of the depth of the LI conjecture is used. In fact much weaker statements would do: the Sidon and sum-free parts only need independence with coefficients in {−1, 0, 1}, which the literature calls "1-independence."

A side point: the set-based formalisation leaves out simplicity of the zeros, which is usually bundled into LI / the Grand Simplicity Hypothesis. That doesn't save the result.

**3. Novelty.** The result is folklore. That LI forbids relations like γ₁+γ₂ = γ₃+γ₄ or γ₁/γ₂ ∈ ℚ is immediate, and the literature studies exactly these small-coefficient relations. One paper reports that the first 20 ordinates have no relations with coefficients in {−1, 0, 1}, and that a later study showed the first 500 have no relations with coefficients up to 10⁵ ("10⁵-independent"). That is more than this result, unconditionally, for those zeros. I found no source stating the "Sidon / sum-free" wording, but it is only a relabelling of trivial consequences.

Search: "linear independence hypothesis zeta zeros ordinates implies no relation γ1+γ2=γ3+γ4 irrational ratio".

Sources:
- [Linear relations of zeroes of the zeta-function (arXiv 1209.3843)](https://ar5iv.labs.arxiv.org/html/1209.3843)
- [An effective Linear Independence conjecture for the zeros of the Riemann zeta function (arXiv 2311.04860)](https://arxiv.org/pdf/2311.04860)
- [AMS abstract on LI / Grand Simplicity Hypothesis](https://www.ams.org/amsmtgs/2165_abstracts/1050-11-7.pdf)
- [Kowalski, Large sieve … independence of the zeros (arXiv 0807.2118)](https://arxiv.org/pdf/0807.2118)
