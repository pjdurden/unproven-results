# Under the sunflower conjecture, a sunflower-free family on n points has at most choose(n, j) · C^(k−j) / choose(k, j) members, for every j ≤ k

- Hypothesis: #59 Sunflower conjecture ([file](../../hypotheses/059-sunflower-conjecture.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [059-under-the-sunflower-conjecture-a-sunflower-free-family-on-n-try1.lean](059-under-the-sunflower-conjecture-a-sunflower-free-family-on-n-try1.lean)

## Result
For each r there is a constant C with the following property. Take any n, any k, any j ≤ k, and any family F of k-element subsets of {0, ..., n−1} in which no r members form a sunflower. Then

  |F| · choose(k, j) ≤ choose(n, j) · C^(k−j).

The bound slides between two extremes. At j = k it is the trivial count |F| ≤ choose(n, k). At j = 0 it is the single-exponential bound C^k. For j in between, a single exponential C^(k−j) is paid only on the part of each set outside a j-set "core". This is the form of the bound used in the Erdős–Szemerédi argument for sunflower-free families over a fixed ground set.

## How it follows from the hypothesis
1. **Links stay sunflower-free.** Fix a set Y with |Y| = j. Its link is L_Y = { A \ Y : A ∈ F, Y ⊆ A }. This is a family of (k−j)-element sets. The map A ↦ A \ Y is injective on the members of F that contain Y, so |L_Y| equals the number of members of F containing Y.
2. **Lifting sunflowers.** Suppose L_Y contains r distinct sets B_1, ..., B_r with all pairwise intersections equal to Z. Every B_i is disjoint from Y, so the sets B_i ∪ Y are distinct members of F. Their pairwise intersections are all Z ∪ Y, so they form an r-sunflower in F, which F does not have.
3. **Applying the hypothesis to the link.** The hypothesis at uniformity k−j, together with step 2, gives |{A ∈ F : Y ⊆ A}| = |L_Y| ≤ C^(k−j).
4. **Double counting.** Count the pairs (A, Y) with A ∈ F, Y ⊆ A and |Y| = j, where Y ranges over the j-subsets of {0, ..., n−1}. Counting by A gives |F| · choose(k, j). Counting by Y gives the sum over Y of |{A ∈ F : Y ⊆ A}|.
5. **Summing.** By step 3 each term of that sum is at most C^(k−j). There are choose(n, j) terms, which gives the bound.
6. **Converse (Lean `reverse`).** Take j = 0. Any finite family lies inside some {0, ..., n−1}, so the Result gives |F| ≤ C^k for every sunflower-free k-uniform family. That is exactly the Hypothesis. So the Result is equivalent to the sunflower conjecture.

## Why the hypothesis is needed
At j = 0 the Result says that every k-uniform family with no r-sunflower has at most C^k members. That is the Erdős–Rado sunflower conjecture itself, and it is open; `reverse` proves this formally. Without the hypothesis, the best known bounds grow faster than any C^k. So no proof of the Result can avoid the conjecture's content.

```lean
/-- For every `r` there is a constant `C` such that every family `F` of `k`-subsets of
`{0, ..., n-1}` with no `r`-sunflower satisfies
`|F| * choose k j ≤ choose n j * C^(k-j)` for all `j ≤ k`. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ C : ℕ, ∀ n k j : ℕ, j ≤ k → ∀ F : Finset (Finset ℕ),
    F ⊆ (Finset.range n).powersetCard k →
    (∀ S ⊆ F, S.card = r → ¬ IsSunflowerFamily S) →
    F.card * k.choose j ≤ n.choose j * C ^ (k - j)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English text says what the Lean `Result` says and no more. The constant C depends only on r. The bound |F|·C(k,j) ≤ C(n,j)·C^(k−j) is claimed for all n, k and all j ≤ k, over k-subsets of {0,…,n−1} with no r-sunflower. The small cases r = 0, 1, 2 come out consistently in both statements: for r = 0 no family qualifies, for r = 1 the family must be empty, and for r = 2 it has at most one member. The background remark that, unconditionally, the best known bounds (Alweiss–Lovett–Wu–Zhang and later work, about (r·log k)^k) are not single-exponential is also correct.
- **FROM_WILD: NO, because the Result is a restatement.** The writeup itself proves (`reverse`) that the j = 0 case is exactly the Hypothesis, after relabelling the ground set into range n, so Result ⇔ Hypothesis. For other values of j there is nothing new beyond the standard link-and-double-count step: take the link of a j-set, apply the hypothesis at uniformity k−j, add Y back to lift a sunflower, then average over all j-sets. That step is routine. The theorem does depend on the conjecture, but only because it is the conjecture plus a textbook averaging step. It contains no new consequence of the wild part, so it falls under "restatement / special case", which means NO.
- **NOVELTY: KNOWN.** This link/averaging bound is the standard step in Erdős–Szemerédi (1978), where they derive "Erdős–Rado conjecture ⇒ sunflower-free families on [n] have size ≤ 2^((1−ε)n)" with ε = 1/(4c). The writeup itself names it as "the form used in the Erdős–Szemerédi argument". The ES78 implication is quoted as Theorem 2.3 in the ECCC report cited below. I did not fetch the original 1978 proof text, so the link step is identified from the standard argument and the writeup's own attribution, not checked line by line. Search used: "Erdős–Szemerédi sunflower-free family subsets of [n] bound link argument sunflower conjecture implies".
- **Verdict:** I wouldn't keep it. It is the open conjecture combined with a folklore averaging step and is formally equivalent to the hypothesis.

Sources:
- [Wikipedia – Sunflower (mathematics)](https://en.wikipedia.org/wiki/Sunflower_(mathematics))
- [ECCC report 2011/067 (quotes ES78 Theorem 2.3)](https://eccc.weizmann.ac.il/report/2011/067/download)
- [Naslund–Sawin, Upper bounds for sunflower-free sets](https://arxiv.org/abs/1606.09575v1)
- [Bucić–He–Lee, Proof of the Erdős–Szemerédi sunflower conjecture (preprint)](https://arxiv.org/pdf/2610.26686)
