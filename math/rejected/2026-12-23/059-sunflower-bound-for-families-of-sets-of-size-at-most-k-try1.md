# Sunflower bound for families of sets of size at most k

- Hypothesis: #59 Sunflower conjecture ([file](../../hypotheses/059-sunflower-conjecture.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [059-sunflower-bound-for-families-of-sets-of-size-at-most-k-try1.lean](059-sunflower-bound-for-families-of-sets-of-size-at-most-k-try1.lean)

## Result
Fix r. There is a constant D such that, for every k, any family of more than D^k distinct finite sets of natural numbers, each with at most k elements, contains r distinct sets that form a sunflower. The sets in the family do not have to be the same size.

## How it follows from the hypothesis
1. Fix r. The hypothesis gives a constant C for sets of size exactly k. Set D = 2(C+1).
2. A simple induction gives k + 1 ≤ 2^k. So (k+1)(C+1)^k ≤ (2(C+1))^k = D^k < |F|.
3. Sort the members of F by size. There are k+1 possible sizes, 0 through k. By the pigeonhole principle, some size j ≤ k has more than (C+1)^k members of F.
4. Because j ≤ k and C+1 ≥ 1, we have C^j ≤ (C+1)^j ≤ (C+1)^k. So the size-j class has more than C^j members, and every member has exactly j elements.
5. Apply the hypothesis to that class with k = j. This gives r distinct sets that form a sunflower. They lie in the size-j class, so they also lie in F.

## Why the hypothesis is needed
The result implies the hypothesis right away, because a family of sets of size exactly k is also a family of sets of size at most k. The `reverse` theorem below proves this direction. So the two statements are equivalent, and proving the result without the hypothesis would settle the open Erdős–Rado sunflower conjecture. The best bounds proved so far grow faster than any single exponential in k. Also, the pigeonhole step costs a factor of k+1, and a single-exponential bound can only absorb that factor if the original bound is itself single exponential.

```lean
/-- Uniform sunflower bound for families of sets of size at most `k`. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ D : ℕ, ∀ k : ℕ, ∀ F : Finset (Finset ℕ),
    (∀ A ∈ F, A.card ≤ k) → D ^ k < F.card →
      ∃ S : Finset (Finset ℕ), S ⊆ F ∧ S.card = r ∧ IsSunflowerFamily S
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: This is worth nothing new. The match is exact: the English says "more than D^k distinct sets of naturals, each with at most k elements, contain r distinct sets forming a sunflower", and that is what `Result` says. The Lean edge cases (r = 0 or 1, k = 0) are harmless. The problem is FROM_WILD. `Result` is not a consequence of the conjecture. It is the conjecture written in its usual non-uniform form, and the write-up admits this (the `reverse` theorem proves the two are equivalent). The only step is pigeonhole over the k+1 possible sizes, absorbed by k+1 ≤ 2^k. That is routine reformulation, and the hypothesis is used as a restatement. It is also well known that the "at most k" and "exactly k" versions are equivalent. The usual argument pads each smaller set with private new elements. Erdős–Rado's own lemma and most textbooks state it for sets of size at most k. Search: "sunflower lemma family of sets 'at most k' elements Erdős–Rado bound". Sources: [Jukna, Extremal Combinatorics ch. 7](https://web.vu.lt/mif/s.jukna/EC_Book/sample/79-80.pdf) states the at-most-k form. [The Story of Sunflowers (arXiv 2509.14790)](https://arxiv.org/html/2509.14790v1) says outright that the at-most-k version follows from the k-uniform one by padding. [Wikipedia: Sunflower (mathematics)](https://Www.Wikipedia.org/wiki/Delta_lemma) covers the conjecture and the at-most-k statement. Recommendation: discard.
