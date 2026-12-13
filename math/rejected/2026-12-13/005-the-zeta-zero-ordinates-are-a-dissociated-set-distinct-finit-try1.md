# The zeta zero ordinates are a dissociated set (distinct finite subsets have distinct sums)

- Hypothesis: #5 Linear independence of zeta zeros ([file](../../hypotheses/005-linear-independence-of-zeta-zeros.md), [Lean](../../formal/H005.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [005-the-zeta-zero-ordinates-are-a-dissociated-set-distinct-finit-try1.lean](005-the-zeta-zero-ordinates-are-a-dissociated-set-distinct-finit-try1.lean)

## Result
Take any two finite sets A and B of positive ordinates of nontrivial zeros of the Riemann zeta function. If the ordinates in A add up to the same number as the ordinates in B, then A = B. Put another way, a finite collection of zero ordinates is determined by its sum. Some special cases:
- no ordinate is the sum of other ordinates (for example γ₃ ≠ γ₁ + γ₂),
- no two different pairs of ordinates have the same sum,
- no ordinate equals the sum of a finite set of other ordinates.

## How it follows from the hypothesis
1. Suppose A and B are finite sets of ordinates with ∑A = ∑B. Define a coefficient on the reals: c(y) = [y ∈ A] − [y ∈ B], with values in ℚ.
2. A helper lemma: if T ⊆ S, then ∑_{y∈S} [y∈T]·y = ∑_{y∈T} y. The terms outside T are zero, and the terms inside T have coefficient 1.
3. Apply step 2 to A and to B inside S = A ∪ B. Splitting the difference gives ∑_{y∈A∪B} c(y)·y = ∑A − ∑B = 0.
4. Every element of A ∪ B is an ordinate. So A ∪ B lifts to a finset s of the index type `zetaZeroOrdinates`, and pushing s back down through the subtype embedding gives A ∪ B again. Hence ∑_{x∈s} c(x)·x = 0. This is a rational linear relation among the ordinates.
5. By linear independence over ℚ (`linearIndependent_iff'`), every coefficient c(x) with x ∈ s is zero.
6. If y ∈ A but y ∉ B, then c(y) = 1 − 0 = 1 ≠ 0, which is a contradiction. The case y ∈ B, y ∉ A is symmetric. So A = B.

## Why the hypothesis is needed
The statement says real numbers coming from zeta zeros satisfy no subset-sum coincidences. That is an open arithmetic statement about the zeros. It rules out, for instance, γ₁ + γ₂ = γ₃, and nothing currently known excludes that. Mathlib knows nothing about where the zeros are, or even that any exist, so Result cannot be checked or ruled out from the definition of ζ. The only thing that removes all such coincidences is the lack of rational relations among the ordinates, which is exactly what Hypothesis says. Result is strictly weaker than Hypothesis: it only covers relations with coefficients in {−1, 0, 1} and with each ordinate appearing at most once on each side. So it is a consequence of the hypothesis, not a restatement of it.

```lean
/-- Distinct finite sets of positive zeta zero ordinates have distinct sums. -/
def Result : Prop :=
  ∀ A B : Finset ℝ, (↑A : Set ℝ) ⊆ zetaZeroOrdinates → (↑B : Set ℝ) ⊆ zetaZeroOrdinates →
    ∑ x ∈ A, x = ∑ x ∈ B, x → A = B
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English matches the Lean exactly. Result says that for any two finite sets of reals, both inside `zetaZeroOrdinates`, equal sums force A = B. In other words, the set is dissociated, and the English claims nothing more. The listed special cases (γ₃ ≠ γ₁+γ₂, no two pairs with equal sums) are true instances. One modelling point: the Lean definition takes zeros in the open strip 0 < Re s < 1 with Im s > 0. That is the standard set of nontrivial-zero ordinates, so there is no mismatch. The trivial zeros sit on the real axis and are excluded by γ > 0.
- **FROM_WILD:** This is a direct special case of the hypothesis. It is ℚ-linear independence restricted to coefficients in {−1, 0, 1}. The proof just builds the coefficient function [y∈A] − [y∈B] and applies `linearIndependent_iff'`. That is textbook linear algebra, the same as saying "a linearly independent set is dissociated", with nothing about ζ involved. The write-up itself says Result is "strictly weaker than Hypothesis" and only covers relations with coefficients in {−1, 0, 1}. Under the rubric ("restatement or special case" → NO), this fails. The hypothesis is used only by instantiating it, and none of the analytic or arithmetic content of LI (the Ingham/Mertens consequences, limiting distributions, and so on) appears.
- **NOVELTY:** This consequence is folklore and follows immediately from LI. Best's paper (the cited source, arXiv 1209.3843) studies exactly this kind of bounded-coefficient weakening. Its "m-independence" asks that relations with |coefficients| ≤ m vanish, and dissociation is the m = 1 case. It also gives numerical checks for the first n zeros. So the statement is already known and studied, and in a stronger quantitative form. My search turned up no source that states "dissociated" in those exact words, but the content is trivially known.
- **Verdict:** Don't keep it. It's a correct but trivial special case of the hypothesis, with no new mathematics.
- Searches: "linear independence hypothesis zeta zeros implies no γ1+γ2=γ3 subset sums distinct dissociated".

Sources:
- [Best, Linear relations of zeroes of the zeta-function (arXiv 1209.3843)](https://arxiv.org/pdf/1209.3843)
- [ar5iv version of the same paper](https://ar5iv.labs.arxiv.org/html/1209.3843)
- [An effective Linear Independence conjecture for the zeros of the Riemann zeta function (arXiv 2311.04860)](https://arxiv.org/pdf/2311.04860)
- [arXiv 1502.05294](https://arxiv.org/abs/1502.05294)
