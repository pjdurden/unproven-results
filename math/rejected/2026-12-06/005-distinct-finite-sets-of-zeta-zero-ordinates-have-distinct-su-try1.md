# Distinct finite sets of zeta zero ordinates have distinct sums

- Hypothesis: #5 Linear independence of zeta zeros ([file](../../hypotheses/005-linear-independence-of-zeta-zeros.md), [Lean](../../formal/H005.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [005-distinct-finite-sets-of-zeta-zero-ordinates-have-distinct-su-try1.lean](005-distinct-finite-sets-of-zeta-zero-ordinates-have-distinct-su-try1.lean)

## Result
Take two finite sets S and T of positive ordinates of nontrivial zeros of the Riemann zeta function. If the ordinates in S add up to the same number as the ordinates in T, then S = T. Put another way, the ordinates form a dissociated set: no subset sum is repeated. One special case is that no ordinate equals the sum of two or more other ordinates, so for example γ₁ + γ₂ ≠ γ₃.

## How it follows from the hypothesis
1. Let S and T be finite sets of ordinates with equal sums. Define a rational weight on reals by c(x) = [x ∈ S] − [x ∈ T].
2. Pull the finite set S ∪ T back to a finite set U of elements of the subtype of ordinates. The coordinate map is injective, and every point of S ∪ T is an ordinate. So the sum over U of c(γ)·γ equals the sum over S ∪ T of c(x)·x.
3. For each x, c(x)·x = (x if x ∈ S, else 0) − (x if x ∈ T, else 0). Summing over S ∪ T gives ΣS − ΣT, which is 0 by assumption.
4. Step 3 gives a vanishing ℚ-linear combination of finitely many distinct ordinates. The hypothesis says the ordinates are linearly independent over ℚ, so every coefficient c(x) with x ∈ S ∪ T is 0.
5. If x ∈ S but x ∉ T, then c(x) = 1. If x ∈ T but x ∉ S, then c(x) = −1. Both contradict step 4, so S = T.

## Why the hypothesis is needed
Without the hypothesis, nothing rules out an additive coincidence among zeta zero ordinates, such as γ₁ + γ₂ = γ₃ or γ₁ + γ₄ = γ₂ + γ₃. Whether such relations can occur is open, and the statement is exactly a ban on all 0/±1 integer relations among the ordinates. Mathlib knows nothing about where the zeros lie that could exclude these relations. The converse fails in general: sets like {1, 2, 4} have distinct subset sums but are linearly dependent over ℚ. So the result is a real consequence of the hypothesis and not a restatement of it.

```lean
/-- Distinct finite sets of positive ordinates of nontrivial zeta zeros have distinct sums. -/
def Result : Prop :=
  ∀ S T : Finset ℝ, (↑S : Set ℝ) ⊆ zetaZeroOrdinates → (↑T : Set ℝ) ⊆ zetaZeroOrdinates →
    ∑ x ∈ S, x = ∑ x ∈ T, x → S = T
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Match.** The English says the same thing as `Result`: equal sums over finite sets S, T of ordinates force S = T. That is the dissociated-set property. The special case it mentions (no ordinate equals the sum of two or more other ordinates) does follow from it. The claim doesn't go beyond what `Result` says.

**From the wild part.** The result does need the hypothesis, but it is just a special case of it. Linear independence over ℚ rules out every nontrivial rational relation. `Result` only rules out relations whose coefficients are 0, +1 or −1, i.e. c(x) = [x∈S] − [x∈T]. Plugging those coefficients into the definition of linear independence takes one line. The proof never uses any arithmetic about where zeta zeros lie. The "Why the hypothesis is needed" section points out that the converse fails, which only shows `Result` is weaker than the hypothesis. It doesn't show that anything new has been derived. Under the "special case" criterion, this is a NO.

**Novelty.** It's standard that LI makes all bounded-integer-coefficient combinations of ordinates distinct, so 0/±1 sums are distinct in particular. Martin and Ng's Effective LI paper (arXiv 2311.04860) says this explicitly: under LI, combinations with coefficients bounded by N(T) are all distinct and number (2N(T))^N(T). The source paper (arXiv 1209.3843) studies small-coefficient relations among the zeros. It also cites Best's computations showing no such dependencies among the first 20 zeros, and Grosswald / Anderson–Stark / Diamond's weaker versions of LI. Search query used: "linear independence hypothesis zeta zeros implies no relation γ1+γ2=γ3 subset sums distinct".

Verdict: not worth keeping. It's a trivial corollary of the hypothesis and is already stated in the literature.

Sources:
- [Linear relations of zeroes of the zeta-function (arXiv 1209.3843)](https://arxiv.org/pdf/1209.3843)
- [ar5iv version of 1209.3843](https://ar5iv.labs.arxiv.org/html/1209.3843)
- [An effective Linear Independence conjecture for the zeros of the Riemann zeta function (arXiv 2311.04860)](https://arxiv.org/pdf/2311.04860)
- [arXiv 2311.04860v2 html](https://arxiv.org/html/2311.04860v2)
