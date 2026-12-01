# The sunflower conjecture extends to families of sets of size at most k, with all petals of one size

- Hypothesis: #59 Sunflower conjecture ([file](../../hypotheses/059-sunflower-conjecture.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [059-the-sunflower-conjecture-extends-to-families-of-sets-of-size-try1.lean](059-the-sunflower-conjecture-extends-to-families-of-sets-of-size-try1.lean)

## Result
For every r there is a constant D(r) with the following property. Take any k and any family of more than D(r)^k distinct finite sets of natural numbers, where each set has at most k elements. Then the family contains r distinct sets that form a sunflower (every pair has the same intersection), and all r of these sets have the same size.

The sets in the family may have different sizes. Even so, the conclusion is a uniform sunflower inside it, and the threshold is still single exponential in k. Restricting to families where every set has size exactly k gives back the hypothesis, so the Result is equivalent to the sunflower conjecture. The `reverse` theorem below proves this.

## How it follows from the hypothesis
1. Fix r. The hypothesis gives a constant C for r. Set D = 2(C+1).
2. A short induction shows that k+1 ≤ 2^k for every k (`succ_le_two_pow`).
3. Let F have more than D^k sets, each of size at most k. Map every set to its size, which lies in {0,…,k}. That range has k+1 values. By step 2, (k+1)(C+1)^k ≤ 2^k (C+1)^k = D^k < |F|.
4. Apply the pigeonhole principle (Mathlib's `Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to`). Some size j ≤ k has a fiber G = {A ∈ F : |A| = j} with more than (C+1)^k members.
5. Monotonicity of powers gives C^j ≤ (C+1)^j ≤ (C+1)^k < |G|.
6. G is a family of distinct j-element sets with more than C^j members. The hypothesis applied with k := j gives S ⊆ G with |S| = r, and S is a sunflower.
7. S ⊆ G ⊆ F, and every member of S has size j, so all members of S have the same size.

## Why the hypothesis is needed
The Result implies the hypothesis: apply it to a family where every set has exactly k elements, and drop the equal-size conclusion. So proving the Result outright would settle the Erdős–Rado sunflower conjecture, which is open. The best unconditional bounds grow faster than any single exponential in k, so they are not enough. The hypothesis supplies the single-exponential bound in step 6. Steps 2 to 5 show that the extra factor of k+1, which comes from the unknown sizes, only doubles the base of the exponential.

```lean
/-- Sunflower conjecture for non-uniform families: more than `C ^ k` sets of
size at most `k` always contain `r` sets of a common size forming a sunflower. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ C : ℕ, ∀ k : ℕ, ∀ F : Finset (Finset ℕ),
    (∀ A ∈ F, A.card ≤ k) → C ^ k < F.card →
      ∃ S : Finset (Finset ℕ), S ⊆ F ∧ S.card = r ∧ IsSunflowerFamily S ∧
        ∀ A ∈ S, ∀ B ∈ S, A.card = B.card
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim fits the Lean `Result` exactly. It takes a family of more than D(r)^k distinct finite sets of naturals, each of size at most k. It concludes that there are r distinct members forming a sunflower, all of the same size. It does not overclaim. It also correctly says that the Result is equivalent to the Hypothesis.
- **FROM_WILD.** The answer is NO because the Result is just the Hypothesis restated. The writeup admits the two are equivalent. The only step from one to the other is a size-class pigeonhole: k+1 ≤ 2^k, so the base doubles from C to 2(C+1). This step is a routine exercise. The Hypothesis's one use is to supply its own statement for one fixed size j. Nothing beyond the conjecture itself is gained, so this fails the "restatement or special case" test. Proving the Result tells you nothing that "the sunflower conjecture is true" doesn't already tell you directly.
- **NOVELTY.** The uniform and "size at most k" versions are routinely treated as interchangeable. The classical Erdős–Rado lemma is usually stated for families of sets of size at most k. Its bound is k!(r−1)^k, and the standard argument handles mixed sizes either directly or by pigeonholing on size classes. Survey and lecture sources state the conjecture in either form without comment. I found no paper that writes out the equivalence proof, but it is folklore and too routine to be publishable.
- **Searches.** One query: "sunflower lemma family of sets of size at most k pigeonhole uniform sunflower conjecture equivalent". Sources: [Wikipedia: Sunflower (mathematics)](https://Www.Wikipedia.org/wiki/Delta_lemma), [The Story of Sunflowers (arXiv 2509.14790)](https://arxiv.org/html/2509.14790v1), [Rao, sunflower centennial notes](https://homes.cs.washington.edu/%7Eanuprao/pubs/SunflowerCentenial.pdf), [Jukna, Extremal Combinatorics ch. 7](https://web.vu.lt/mif/s.jukna/EC_Book/sample/79-80.pdf), [MathWorld: Sunflower Conjecture](https://mathworld.wolfram.com/SunflowerConjecture.html).
- **Verdict.** Don't keep it. It is a correct but trivial reformulation of the hypothesis.
