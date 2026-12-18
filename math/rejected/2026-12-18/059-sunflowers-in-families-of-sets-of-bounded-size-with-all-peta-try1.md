# Sunflowers in families of sets of bounded size, with all petals the same size

- Hypothesis: #59 Sunflower conjecture ([file](../../hypotheses/059-sunflower-conjecture.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [059-sunflowers-in-families-of-sets-of-bounded-size-with-all-peta-try1.lean](059-sunflowers-in-families-of-sets-of-bounded-size-with-all-peta-try1.lean)

## Result
For every r there is a constant D with the following property. Take any k and any family F of distinct finite sets of natural numbers, each of size at most k (sizes may differ). If F has more than D^k members, then F contains r distinct sets that form a sunflower, and all r of those sets have the same size.

## How it follows from the hypothesis
1. Fix r. The hypothesis gives a constant C for r. Set D = 2(C+1).
2. Sort F by size. F is covered by the fibers F_j = {A in F : |A| = j} for j = 0, ..., k, so |F| ≤ Σ_{j ≤ k} |F_j|.
3. Suppose every fiber satisfies |F_j| ≤ (C+1)^j. Each (C+1)^j is at most (C+1)^k, so |F| ≤ (k+1)(C+1)^k.
4. By induction on k, k+1 ≤ 2^k. So |F| ≤ 2^k (C+1)^k = D^k, which contradicts |F| > D^k.
5. So some fiber F_j with j ≤ k has |F_j| > (C+1)^j ≥ C^j. F_j is a j-uniform family, so the hypothesis applied at size j gives r of its sets forming a sunflower. They lie in F and all have size j.
6. The converse also holds. A k-uniform family is a family of sets of size at most k, so Result with constant D gives Hypothesis with constant D. Result is therefore equivalent to the conjecture.

## Why the hypothesis is needed
If you restrict Result to families where every set has exactly k elements, it says exactly what the Erdős–Rado sunflower conjecture says, with constant D (step 6). So any proof of Result outright would also prove the conjecture. The best bounds known without the conjecture grow faster than any C^k, roughly like (log k)^k, so they cannot give the single exponential D^k. The extra step is the pigeonhole over sizes in steps 2 to 5. It shows that the single-exponential bound survives when the family mixes sets of different sizes. It also shows the sunflower can be taken inside one size class, at the cost of only a factor 2(C+1)/C in the base.

```lean
/-- Sunflower bound for families of sets of size at most `k` (mixed sizes):
more than `D ^ k` sets force `r` sets of a common size forming a sunflower. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ D : ℕ, ∀ k : ℕ, ∀ F : Finset (Finset ℕ),
    (∀ A ∈ F, A.card ≤ k) → D ^ k < F.card →
      ∃ S : Finset (Finset ℕ), S ⊆ F ∧ S.card = r ∧ IsSunflowerFamily S ∧
        ∃ j : ℕ, ∀ A ∈ S, A.card = j
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English statement matches Result. Both say: for every r there is a D such that any family of distinct finite sets of naturals, each of size at most k, with more than D^k members, contains r distinct sets that form a sunflower and all have the same size j. The English description of the proof is also accurate. There are no degenerate loopholes at k=0 (D^0 = 1 < |F| is impossible, because the empty set is the only set of size 0) or at r ≤ 1 (any 0 or 1 sets form a sunflower). One small point outside the claim itself: the "(log k)^k" description of the best unconditional bound is loose. The actual bounds (Alweiss–Lovett–Wu–Zhang, Rao and others) are about (C·r·log k)^k, and more precisely (C r³ log k log log k)^k for the ALWZ bound. This does not change the verdict.
- **From the wild part:** NO. Result is equivalent to the Hypothesis, as the submission says in step 6. It is a restatement of the conjecture with the constant changed from C to 2(C+1), plus a pigeonhole over set sizes that is about as simple as such arguments get. The hypothesis is used substantively but tautologically: the output is the input in different packaging. Saying "the sunflower conjecture implies the sunflower conjecture for sets of size ≤ k" adds no mathematical content. Under the rubric, a restatement or equivalent reformulation counts as NO.
- **Novelty:** KNOWN. The "at most k" form is how the Erdős–Rado sunflower lemma and conjecture are usually stated (bound k!(r−1)^k for families of sets of size at most k). Going between the uniform and the ≤k versions is folklore: you can pad sets with fresh elements, or pigeonhole on sizes as done here. Wikipedia and the standard sunflower papers (ALWZ, Rao) state or use both forms interchangeably. The only extra in Result is that the sunflower is taken inside a single size class, which falls straight out of the pigeonhole.
- **Verdict:** Not worth keeping. It is a trivial equivalent restatement of the hypothesis.

Sources:
- [Sunflower (mathematics) – Wikipedia](https://Www.Wikipedia.org/wiki/Delta_lemma)
- [arXiv 2003.11202 (Rao / sunflower bounds)](https://arxiv.org/pdf/2003.11202)
- [Rao, Sunflower survey (UW)](https://homes.cs.washington.edu/%7Eanuprao/pubs/SunflowerCentenial.pdf)
- [arXiv 2410.06156 (notes the padding equivalence between uniform and ≤k families)](https://arxiv.org/html/2410.06156v3)
- [Fukuyama, "The Sunflower Conjecture Proven" (claims a proof; unverified and not accepted)](https://arxiv.org/pdf/2212.13609)
