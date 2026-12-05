# Single-exponential sunflower bound for families of sets of size at most k

- Hypothesis: #59 Sunflower conjecture ([file](../../hypotheses/059-sunflower-conjecture.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [059-single-exponential-sunflower-bound-for-families-of-sets-of-s-try1.lean](059-single-exponential-sunflower-bound-for-families-of-sets-of-s-try1.lean)

## Result
For every r there is a constant D such that the following holds for every k. Take any family of distinct finite sets of naturals, each with **at most** k elements. The sets may have different sizes. If the family has more than D^k members, then it contains r distinct sets forming a sunflower, meaning every two of them have the same intersection.

So the conjectured single-exponential bound is not limited to families where every set has exactly k elements. It also covers families with mixed sizes up to k, and the base only goes up by one.

## How it follows from the hypothesis
1. Fix r. The hypothesis gives a constant C for k-uniform families. Take D = C + 1.
2. Let F be a family of sets of size at most k with (C+1)^k < |F|. Suppose, for contradiction, that F has no r-sunflower.
3. Split F into layers F_j = {A in F : |A| = j} for j = 0, ..., k. Each layer is j-uniform and is a subfamily of F. A sunflower inside F_j would also be a sunflower inside F. So the hypothesis, applied to F_j, gives |F_j| ≤ C^j.
4. Every member of F has size in {0, ..., k}, so |F| = Σ_{j≤k} |F_j| ≤ Σ_{j≤k} C^j.
5. By the binomial theorem, (C+1)^k = Σ_{j≤k} C(k,j) C^j. Each C(k,j) ≥ 1 for j ≤ k, so Σ_{j≤k} C^j ≤ (C+1)^k.
6. Steps 4 and 5 give |F| ≤ (C+1)^k, which contradicts step 2.

## Why the hypothesis is needed
The Result is equivalent to the hypothesis. A k-uniform family is a special case of a family of sets of size at most k, so the Result with D gives the hypothesis with C = D. This is the `reverse` theorem below. Proving the Result outright would therefore settle the Erdős–Rado sunflower conjecture, which is open. Without the hypothesis, the best known bounds grow faster than single-exponential in k, such as the classical (r-1)^k k!.

```lean
/-- Non-uniform sunflower bound: for each `r` there is a constant `D` such that
every family of more than `D ^ k` distinct sets, each of size at most `k`,
contains `r` distinct sets forming a sunflower. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ D : ℕ, ∀ k : ℕ, ∀ F : Finset (Finset ℕ),
    (∀ A ∈ F, A.card ≤ k) → D ^ k < F.card →
      ∃ S : Finset (Finset ℕ), S ⊆ F ∧ S.card = r ∧ IsSunflowerFamily S
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Not worth keeping.

- **Match.** The English text says what Result says: for each r there is a D, the sets have size at most k, the family has more than D^k members, and it contains r distinct sets that form a sunflower. The extra commentary is accurate too: "base goes up by one" (D = C+1), and the claim that Result is equivalent to Hypothesis.
- **From the wild part.** No. The write-up says itself that Result is equivalent to Hypothesis. One direction is a special case. The other is a routine layer-by-layer sum, Σ_{j≤k} C^j ≤ (C+1)^k. So Result is the conjecture restated, and the hypothesis does all the work. Nothing new is derived from it. The standard formulation of the problem already uses sets of size at most k. Erdős–Rado define φ(k,s) as the maximum size of a family of sets of size ≤ k with no Δ-system with s+1 members. The conjecture is usually stated in exactly that non-uniform form. The usual "pad short sets with new elements" argument shows the two versions are equivalent, even without the +1 in the base. I don't think this is worth keeping.
- **Novelty.** Known. The Delta-system survey states the Erdős–Rado bound φ(k,s) ≤ k!·s^k directly for sets of size ≤ k. It also notes that uniform families attain the maximum, by the padding argument above. The Wikipedia article and the Rao and "Story of Sunflowers" surveys also state the conjecture for "size at most k" families. The search found no source that explicitly calls the two versions equivalent. That step rests on the padding argument.
- **Search:** "sunflower lemma family of sets of size at most k Erdős–Rado non-uniform equivalent".

Sources:
- [Delta-system method: a survey (arXiv 2508.20132)](https://arxiv.org/pdf/2508.20132)
- [Sunflower (mathematics), Wikipedia](https://Www.Wikipedia.org/wiki/Delta_lemma)
- [The Story of Sunflowers (arXiv 2509.14790)](https://arxiv.org/html/2509.14790v1)
- [Rao, Sunflower centennial notes](https://homes.cs.washington.edu/%7Eanuprao/pubs/SunflowerCentenial.pdf)
