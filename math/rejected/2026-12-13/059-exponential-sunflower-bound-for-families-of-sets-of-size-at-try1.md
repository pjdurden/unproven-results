# Exponential sunflower bound for families of sets of size at most k

- Hypothesis: #59 Sunflower conjecture ([file](../../hypotheses/059-sunflower-conjecture.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [059-exponential-sunflower-bound-for-families-of-sets-of-size-at-try1.lean](059-exponential-sunflower-bound-for-families-of-sets-of-size-at-try1.lean)

## Result
For every r there is a constant D such that any family of more than D^k distinct finite sets of natural numbers, each of size **at most** k, contains r distinct sets that form a sunflower. The sets need not all have the same size.

## How it follows from the hypothesis
1. Fix r. The hypothesis gives a constant C for k-uniform families. Set D = 2(C+1).
2. Take a family F of sets of size at most k with D^k < |F|. Assume, for contradiction, that F contains no r-element sunflower.
3. For each j ≤ k, let F_j be the sets in F of size exactly j. F_j is j-uniform, and any sunflower in F_j is also a sunflower in F. So the hypothesis forces |F_j| ≤ C^j. Since C^j ≤ (C+1)^j ≤ (C+1)^k, we get |F_j| ≤ (C+1)^k.
4. Every set in F has size in {0, ..., k}. Splitting F by size gives |F| = Σ_{j ≤ k} |F_j| ≤ (k+1)(C+1)^k.
5. By induction, k+1 ≤ 2^k. So |F| ≤ 2^k (C+1)^k = D^k, which contradicts D^k < |F|.

## Why the hypothesis is needed
The Result contains the hypothesis as a special case: a k-uniform family is in particular a family of sets of size at most k. So Result implies Hypothesis, and the `reverse` theorem below proves this. Proving Result outright would therefore settle the Erdős–Rado sunflower conjecture, which is open. In Result, the exponential bound comes entirely from the assumed constant C. The rest of the argument only collects the different set sizes back together, and that costs no more than a factor of 2^k.

```lean
/-- Non-uniform sunflower bound: every family of more than `D ^ k` distinct sets,
each of size at most `k`, contains `r` distinct sets forming a sunflower. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ D : ℕ, ∀ k : ℕ, ∀ F : Finset (Finset ℕ),
    (∀ A ∈ F, A.card ≤ k) → D ^ k < F.card →
      ∃ S : Finset (Finset ℕ), S ⊆ F ∧ S.card = r ∧ IsSunflowerFamily S
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English says what the Lean `Result` says. It covers distinct sets of size at most k, more than D^k of them, and gives r distinct sets that form a sunflower. Neither version claims more than the other. The edge cases are fine: at k=0, D^0 = 1 < |F| would need two distinct empty sets, which cannot happen.
- **FROM_WILD = NO.** The Result is the conjecture itself, just reworded. The write-up proves the reverse implication, so Result ⇔ Hypothesis. The forward direction only splits the family by set size, which costs a factor of k+1 ≤ 2^k. That does nothing with the wild content. It just repackages it. The literature treats the uniform and non-uniform versions as the same statement. One standard argument pads smaller sets with new elements, which preserves sunflowers. Many sources state the conjecture directly for sets of size at most k. Under the rules ("restatement or special case"), this is NO.
- **NOVELTY = KNOWN.**
  - The Erdős–Rado lemma is usually stated for families of sets of size ≤ k, with the bound k!(r−1)^k.
  - Surveys state the conjecture as: "a family of sets each of cardinality at most m includes a k-sunflower if |F| > c_k^m".
  - Papers note that the at-most-k and uniform formulations are equivalent.
  - The search query was: sunflower conjecture "of size at most k" equivalent uniform.
- **Side note.** An arXiv preprint, "The Sunflower Conjecture Proven" (2212.13609), claims a proof of the at-most-m version with the bound (ck^4)^m. I haven't checked it, and it doesn't appear to be accepted. Either way, it doesn't change the verdict.
- **Verdict.** Not worth keeping. It's a trivial reformulation of the hypothesis, not a consequence of it.

Sources:
- [Sunflower (mathematics) ,  Wikipedia](https://Www.Wikipedia.org/wiki/Delta_lemma)
- [arXiv 2605.21208 (padding equivalence)](https://arxiv.org/pdf/2605.21208)
- [arXiv 2410.06156](https://arxiv.org/html/2410.06156v3)
- [Alweiss–Lovett–Wu–Zhang, arXiv 1908.08483 / 2003.11202](https://arxiv.org/pdf/2003.11202)
- [Rao, Sunflower survey](https://homes.cs.washington.edu/%7Eanuprao/pubs/SunflowerCentenial.pdf)
- [The Sunflower Conjecture Proven (preprint), arXiv 2212.13609](https://arxiv.org/pdf/2212.13609)
